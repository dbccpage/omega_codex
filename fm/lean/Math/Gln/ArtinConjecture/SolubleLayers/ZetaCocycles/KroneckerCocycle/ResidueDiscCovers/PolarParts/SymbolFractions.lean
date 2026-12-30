import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.MeromorphicFractions
noncomputable section
open Set
open scoped Matrix
namespace ArtinSoluble.C.Rec.Disc.Sym
variable {p : ℕ} [Fact p.Prime] {ι X V : Type} [Fintype ι] [DecidableEq ι] [TopologicalSpace V] {D : Disc p ι X}
  {P f : ι → X → ℂ_[p]} {v : V → X} {Ψ : V → ℂ_[p]} {g u : X → ℂ_[p]} {α : M p ι} {W : Set V}

theorem sub_mul (h : D.IsFin α) (hg : g ∈ D.hol) (hu : u ∈ D.hol) : D.mul (g - u) α = D.mul g α - D.mul u α := by
  rw [eq_sub_iff_add_eq, ← h.add_mul (sub_mem hg hu) hu, sub_add_cancel]

def ann (h : D.IsFin α) : Ideal D.hol where
  carrier := {g | D.mul g α = 0}
  zero_mem' := (mul_const 0 α).trans (zero_smul _ _)
  add_mem' {a b} (x : _ = _) (y : _ = _) := (h.add_mul a.2 b.2).trans (by rw [x, y, add_zero])
  smul_mem' a b (y : _ = _) := (h.mul_mul a.2 b.2).trans (by rw [y]; exact Symb.ofFun_eq (by simp))

theorem mem_iff (h : D.IsSys P) (hg : g ∈ D.hol) : g ∈ D.ideal P ↔ D.mul g (D.inv P) = 0 := by
  simpa [show ∃ r, r ∈ D.int from ⟨0, zero_mem _⟩] using (h.norm_le_iff hg 0).symm

theorem closed (h : D.IsSys P) (hg : g ∈ D.hol) (a : D.Approx (D.ideal P) g) : g ∈ D.ideal P := by
  obtain ⟨ρ, l, B, H⟩ := h.isFin.norm_mul_le
  refine (mem_iff h hg).2 (Symb.eq_of_close fun ε hε => ?_)
  obtain ⟨δ, d0, d1⟩ := exists_pos_mul_lt hε B
  obtain ⟨u, hu, e⟩ := a ρ l δ d0
  have m := ReciprocityFractions.toHol hu (Div.sys_hol h)
  rw [← (mem_iff h m).1 hu, ← sub_mul h.isFin hg m]
  exact (H _ (sub_mem hg m) δ e).trans d1.le

theorem mem_span {P : ι → D.hol} {g : D.hol} : g ∈ Ideal.span (range P) ↔ g.1 ∈ D.ideal fun i => (P i).1 := by
  rw [Ideal.mem_span_range_iff_exists_fun, ideal, Submodule.mem_span_range_iff_exists_fun]
  simp [Subtype.ext_iff, Subring.smul_def]

theorem of_sat {P G : ι → D.hol} {g : D.hol} (h : D.IsSys fun i => P i) {r : ℕ} (e : g * ∏ i, P i ^ r = ∑ i, G i * P i ^ (r + 1)) :
    g.1 ∈ D.ideal fun i => (P i).1 := by
  have s := h.pow fun _ => r + 1
  have d : Matrix.diagonal (fun i => (P i).1 ^ r) *ᵥ (fun i => (P i).1) = fun i => (P i).1 ^ (r + 1) :=
    funext fun i => by rw [Matrix.mulVec_diagonal, pow_succ]
  rw [mem_iff h g.2, inv_eq_mul_det (A := .diagonal fun i => (P i).1 ^ r) h.1 (fun i j => by
    rw [Matrix.diagonal_apply]; split_ifs; exacts [pow_mem (h.1 i) _, zero_mem _]) (d ▸ s), d, Matrix.det_diagonal,
    ← s.isFin.mul_mul g.2 (prod_mem fun i _ => pow_mem (P i).2 _)]
  simpa using (mem_iff s (g * ∏ i, P i ^ r).2).1 ((mem_span (P := fun i => P i ^ (r + 1))).1 (Ideal.mem_span_range_iff_exists_fun.2 ⟨G, e.symm⟩))

theorem ok (hv : D.IsZeros f v) (h1 : IsLocallyConstant Ψ) (h2 : HasCompactSupport Ψ) (hg : g ∈ D.hol) : D.FractionHypotheses f v Ψ g 1 :=
  ⟨hv, h1, h2, hg, one_mem _, fun _ _ => one_ne_zero⟩

theorem fractionHypotheses_indicator (hv : D.IsZeros f v) (o : IsClopen W) (c : IsCompact W) (hg : g ∈ D.hol) : D.FractionHypotheses f v (W.indicator 1) g 1 :=
  ok hv (LocallyConstant.indicator 1 o).2 (.intro' c o.1 fun _ h => indicator_of_notMem h _) hg

theorem num (h : D.FractionHypotheses f v Ψ 1 1) (hg : g ∈ D.hol) : D.mul g (D.frac f v Ψ 1 1) = D.frac f v Ψ g 1 := by rw [h.mul_frac hg, mul_one]

theorem inv_frac {A : Matrix ι ι (X → ℂ_[p])} (hP : D.IsSys P) (hA : ∀ i j, A i j ∈ D.hol) (hv : D.IsZeros f v) (e : A *ᵥ P = f)
    (o : IsClopen W) (c : IsCompact W) (z : ∀ a, (∀ i, P i (v a) = 0) → a ∈ W) : D.inv P = D.frac f v (W.indicator 1) A.det 1 := by
  subst e
  obtain ⟨e, I, e0, e1⟩ := ReciprocityFractions.exists_idem hv o.2 c
  obtain ⟨t, ht, q⟩ := ReciprocityFractions.invert hv hP I.1 fun a h => ne_zero_of_eq_one (e1 a (z a h))
  have le : D.ideal (A *ᵥ P) ≤ D.ideal P := fun _ h => ReciprocityFractions.incl h (ReciprocityFractions.vec_mem hA)
  rw [sup_eq_right.2 le] at q
  have m : e - 1 ∈ D.ideal P := ReciprocityFractions.ofEq (sub_mem (ReciprocityFractions.lmul ht (le I.2)) (ReciprocityFractions.lmul (sub_mem I.1 (one_mem _)) q)) (by ring)
  have r := (hP.isRes (ReciprocityFractions.cmem 1)).congr m
  rw [mul_const, one_smul] at r
  obtain ⟨Q, hQ, eQ⟩ := I.supp
  have hd := ReciprocityFractions.det_hol hA
  exact r.eq_of_det hA (ReciprocityFractions.resEq (ReciprocityFractions.res (fractionHypotheses_indicator hv o c hd) hd I.step (funext fun a => by by_cases h : a ∈ W <;> simp [h, e0, e1]) (by simp))
    (mul_comm _ _)) (hv.exists_isRes hQ I.1 eQ)

theorem compare {P f : ι → D.hol} (B : Matrix ι ι D.hol) (hP : D.IsSys fun i => P i) (hv : D.IsZeros (fun i => f i) v)
    (o : IsClopen W) (c : IsCompact W) (z : ∀ a, (∀ i, (P i).1 (v a) = 0) → a ∈ W) (N : ℕ) (hN : ∀ i, f i ^ (N + 1) ∈ Ideal.span (range P))
    (h : ∀ i, D.frac (fun i => (f i).1 ^ (2 * N + 1 + 1)) v (W.indicator 1) (P i - (B *ᵥ f) i).1 1 = 0) :
    D.mul B.det.1 (D.inv fun i => P i) = D.frac (fun i => f i) v (W.indicator 1) 1 1 := by
  have k (m : ℕ) {g} := fractionHypotheses_indicator (g := g) (hv.pow (k := fun _ => m + 1) fun _ => m.succ_ne_zero) o c
  have k1 := k (2 * N + 1) (one_mem _)
  have up (j m : ℕ) (e : m + j = 2 * N + 1) (g : D.hol) : D.frac (fun i => (f i).1 ^ (j + 1)) v (W.indicator 1) g 1 =
      D.mul (g * ∏ i, f i ^ m).1 (D.frac (fun i => (f i).1 ^ (2 * N + 1 + 1)) v (W.indicator 1) 1 1) := by
    have d : Matrix.diagonal (fun i => (f i).1 ^ m) *ᵥ (fun i => (f i).1 ^ (j + 1)) = fun i => (f i).1 ^ (2 * N + 1 + 1) :=
      funext fun i => by rw [Matrix.mulVec_diagonal, ← e]; ring
    rw [num k1 (Subtype.prop _), ← d]
    exact ((k j g.2).frac_congr (fun i j => by rw [Matrix.diagonal_apply]; split_ifs; exacts [pow_mem (f i).2 _, zero_mem _])
      (by rw [d]; exact k _ (Subtype.prop _)) (by simp [mul_comm])).symm
  obtain ⟨A, hA⟩ : ∃ A : Matrix ι ι D.hol, ∀ i, (A *ᵥ P) i = f i ^ (N + 1) := by
    choose A hA using fun i => Ideal.mem_span_range_iff_exists_fun.1 (hN i); exact ⟨A, hA⟩
  have w := Symb.wiebe_mem (ann k1.isFin) (A := A * B) (B := .diagonal fun i => f i ^ N) (x := f) (y := fun i => f i ^ (N + 1)) (fun i => by
      rw [← hA, ← Matrix.mulVec_mulVec, ← Pi.sub_apply, ← Matrix.mulVec_sub]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ ((num k1 (Subtype.prop _)).trans (h j)))
    (by simp [Matrix.mulVec_diagonal, pow_succ]) fun i => by
      rw [show f i ^ (N + 1) * f i ^ (N + 1) = f i ^ (2 * N + 1 + 1) by ring]
      exact (num k1 (Subtype.prop _)).trans ((RF.congr (k _ (zero_mem _)) (k _ (Subtype.prop _)) (ReciprocityFractions.ofEq (ReciprocityFractions.gen i) (by simp))).trans
        ((num k1 (zero_mem _)).symm.trans (ann k1.isFin).zero_mem))
  rw [_root_.sub_mul, Matrix.det_mul, mul_comm A.det, Matrix.det_diagonal, ← Finset.prod_mul_distrib] at w
  rw [inv_frac (A := D.hol.subtype.mapMatrix A) hP (fun i j => (A i j).2) (k N (one_mem _)).zeros
    (funext fun i => by simpa [Matrix.mulVec, dotProduct] using congrArg Subtype.val (hA i)) o c z, ← RingHom.map_det]
  refine ((k N A.det.2).mul_frac B.det.2).trans ((up N (N + 1) (by ring) (B.det * A.det)).trans
    ((sub_eq_zero.1 ((sub_mul k1.isFin (Subtype.prop _) (Subtype.prop _)).symm.trans w)).trans ?_))
  simpa only [pow_add _ N (N + 1), zero_add, pow_one, one_mul, Subring.coe_one] using (up 0 (N + (N + 1)) (by ring) 1).symm

theorem level (h : D.FractionHypotheses f v Ψ g 1) (hu : u ∈ D.hol) {φ : V → ℂ_[p]} (hφ : IsLocallyConstant φ) (hW : ∀ a, Ψ a ≠ 0 → a ∈ W)
    (H : ∀ c Ψ, IsLocallyConstant Ψ → HasCompactSupport Ψ → (∀ a, Ψ a ≠ 0 → a ∈ W ∧ φ a = c) → D.frac f v Ψ (g - (fun _ => c) * u) 1 = 0) :
    D.frac f v Ψ g 1 = D.frac f v (φ * Ψ) u 1 := by
  classical
  obtain ⟨hv, h1, h2, hg, -, -⟩ := h
  have one (c Ψ) (h1 : IsLocallyConstant Ψ) (h2) (h3 : ∀ a, Ψ a ≠ 0 → a ∈ W ∧ φ a = c) : D.frac f v Ψ g 1 = D.frac f v (φ * Ψ) u 1 :=
    (fun e => by
      have k := ok hv h1 h2 (one_mem _)
      have m := mul_mem (ReciprocityFractions.cmem c) hu
      rw [← num k (sub_mem hg m), sub_mul k.isFin hg m, sub_eq_zero, k.isFin.mul_mul (ReciprocityFractions.cmem c) hu, mul_const, num k hg, num k hu] at e
      rw [e, ← (ok hv h1 h2 hu).frac_smul]
      congr 1; ext a; by_cases z : Ψ a = 0 <;> simp [z, h3] : D.frac f v Ψ (g - (fun _ => c) * u) 1 = 0 → _) (H c Ψ h1 h2 h3)
  obtain ⟨s, hs⟩ := IsCompact.elim_finite_subcover h2 _ hφ.isOpen_fiber fun a _ => mem_iUnion.2 ⟨_, rfl⟩
  replace hs (a) (ha : Ψ a ≠ 0) : φ a ∈ s := by simpa using hs (subset_tsupport _ ha)
  induction s using Finset.induction generalizing Ψ with
  | empty => exact one 0 _ h1 h2 fun a ha => by simpa using hs a ha
  | insert c s _ ih =>
    obtain ⟨A, B, a1, b1, a2, b2, rfl, a3, b3⟩ : ∃ A B : V → ℂ_[p], IsLocallyConstant A ∧ IsLocallyConstant B ∧ HasCompactSupport A ∧
        HasCompactSupport B ∧ A + B = Ψ ∧ (∀ a, A a ≠ 0 → φ a = c ∧ Ψ a ≠ 0) ∧ ∀ a, B a ≠ 0 → φ a ≠ c ∧ Ψ a ≠ 0 :=
      ⟨_, _, hφ.comp₂ h1 fun x y => if x = c then y else 0, hφ.comp₂ h1 fun x y => if x = c then 0 else y, h2.mono (by simp), h2.mono (by simp),
        by ext a; by_cases e : φ a = c <;> simp [e], by simp, by simp⟩
    rw [(ok hv a1 a2 hg).frac_add (ok hv b1 b2 hg), mul_add, (ok hv (hφ.mul a1) a2.mul_left hu).frac_add (ok hv (hφ.mul b1) b2.mul_left hu),
      one c A a1 a2 fun a h => ⟨hW a (a3 a h).2, (a3 a h).1⟩,
      ih (fun a h => hW a (b3 a h).2) b1 b2 fun a h => Finset.mem_of_mem_insert_of_ne (hs a (b3 a h).2) (b3 a h).1]

end ArtinSoluble.C.Rec.Disc.Sym
