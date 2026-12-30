import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LevelData.CommutatorWords
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Partitions.ShiftedSumNorm

open Matrix Fintype
noncomputable section
namespace HeightLimitLattices.Stg
open AbcFoundations HCone

theorem det_symm {Ω : Type} {c : ℕ} {Y : Setoid Ω} (p : Equiv.Perm Ω) (h : Det c Y (Setoid.comap p Y)) :
    Det c (Setoid.comap p.symm Y) Y := fun ω => by
  classical
  obtain ⟨s, a, b⟩ := h (p.symm ω)
  refine ⟨s.image p, Finset.card_image_le.trans a, fun ω' e => ?_⟩
  obtain ⟨x, hx, e'⟩ := b (p.symm ω') e
  refine ⟨p x, Finset.mem_image_of_mem _ hx, ?_⟩
  have : Y (p x) (p (p.symm ω')) := e'
  rwa [p.apply_symm_apply] at this

variable {n m J N : ℕ} [NeZero N] (Mb : CommutatorLevel m → ℕ)
abbrev CellActionIndex (n J : ℕ) := Fin J → ∀ ρ : Idx n m, Fin (Mb (ρ.1.1, 0))
abbrev CellActionSpace (n J N : ℕ) := (Idx n m → ZMod N) × CellActionIndex Mb n J
def ev (N : ℕ) (ξ : CellActionIndex Mb n J) (k : Fin J × Idx n m) : ZMod N := ((ξ k.1 k.2 : ℕ) : ZMod N)
abbrev cl (Z : Idx n m → ZMod N) := cell (fun ρ : Idx n m => Mb ρ.1) Z
abbrev cK (n J N : ℕ) : Setoid (CellActionSpace Mb n J N) := Setoid.ker fun ω => cl Mb ω.1
variable {Mb}

theorem det_inc (hM : ∀ p, Mb p ∣ N) (p : CommutatorLevel m) (v : CellActionSpace Mb n J N → CommutatorLevelWord n m p → ZMod N)
    (hv : ∀ ω ω', cK Mb n J N ω ω' → ∀ w, ∃ d : ℤ, |d| ≤ Mb p ∧ v ω' w = v ω w + d) :
    Det (5 ^ card (Idx n m)) (cK Mb n J N) (Setoid.ker fun ω => cl Mb (ω.1 - inc _ (CommutatorLevelWord n m) p *ᵥ v ω)) := by
  refine heightLimitLattices_lemma1 _ _ N _ (fun ρ : Idx n m => hM ρ.1) _ _ 2 fun ω ω' e ⟨q, w⟩ => ?_
  obtain ⟨d, hd, e₁⟩ := exists_of_div_eq (hM q) (congrFun e ⟨q, w⟩)
  by_cases h : q = p
  · subst h
    obtain ⟨d', hd', e₂⟩ := hv ω ω' e w
    refine ⟨d - d', (abs_sub _ _).trans (by push_cast; linarith), ?_⟩
    simp only [Pi.sub_apply, inc_mulVec_same, e₁, e₂]; push_cast; ring
  · refine ⟨d, by push_cast; linarith [abs_nonneg d], ?_⟩
    simp only [Pi.sub_apply, inc_mulVec_ne h, e₁]; ring

theorem det_s (hM : ∀ p, Mb p ∣ N) {ϱ : ℕ} (i : Bool × Fin m) (h : ϱ * Mb (i.1, i.2.castSucc) ≤ Mb (i.1, i.2.succ))
    (a : Fin n → ℤ) (ha : ∀ l, |a l| ≤ (ϱ : ℤ)) : Det (5 ^ card (Idx n m)) (cK Mb n J N)
      (Setoid.comap (affinePermOnPairs (ev Mb N) (sG J i fun l => a l)).symm (cK Mb n J N)) := by
  rw [sG, comap_lin]
  have e (Z : Idx n m → ZMod N) := sh_inv_mulVec (W := CommutatorLevelWord n m) (commutatorLevel_castSucc_ne_succ i) (tensorLeftMatrix i.2 fun l => (a l : ZMod N)) Z
  simp only [sU, e]
  refine det_inc hM _ _ fun ω ω' e (w : Fin (i.2 + 1) → Fin n) => ?_
  obtain ⟨d, hd, e₁⟩ := exists_of_div_eq (hM _) (congrFun e ⟨(i.1, i.2.castSucc), Fin.tail w⟩)
  refine ⟨a (w 0) * d, ?_, (tensorLeftMatrix_mulVec i.2 _ _ w).trans (Eq.trans ?_ (congrArg (· + _) (tensorLeftMatrix_mulVec i.2 _ _ w).symm))⟩
  · rw [abs_mul]
    refine (mul_le_mul (ha _) hd.le (abs_nonneg _) (by positivity)).trans ?_
    exact_mod_cast h
  · refine (congrArg (_ * ·) e₁).trans ?_
    push_cast; ring

theorem det_τ (hM : ∀ p, Mb p ∣ N) (k : Fin J × Idx n m) (ε : ℤ) (hε : |ε| = 1) : Det (5 ^ card (Idx n m)) (cK Mb n J N)
      (Setoid.comap (affinePermOnPairs (ev Mb N) (tr ((ε : ZMod N) • single (base n m k.2.1.1) k 1))).symm (cK Mb n J N)) := by
  rw [comap_tr]
  have e (v : Fin J × Idx n m → ZMod N) := single_mv (n := n) (m := m) (k.2.1.1, 0) Fin.elim0 k v
  simp only [smul_mulVec, base, e, ← mulVec_smul]
  refine det_inc hM _ _ fun ω ω' _ w => ?_
  refine ⟨ε * ((ω'.2 k.1 k.2 : ℕ) - (ω.2 k.1 k.2 : ℕ)), ?_, ?_⟩
  · rw [abs_mul, hε, one_mul, abs_le]
    have := (ω'.2 k.1 k.2).2
    have := (ω.2 k.1 k.2).2
    omega
  · have key (w₀ : CommutatorLevelWord n m (k.2.1.1, 0)) (c : ZMod N) :
        ((ε : ZMod N) • (Pi.single w₀ c : CommutatorLevelWord n m (k.2.1.1, 0) → ZMod N)) w = ε * c := by
      obtain rfl : w = w₀ := Subsingleton.elim (α := Fin 0 → Fin n) _ _
      simp
    refine (key _ _).trans (Eq.trans ?_ (congrArg (· + _) (key _ _).symm))
    simp only [ev]; push_cast; ring

variable {A : Arith} (Ps : PartitionPartySystem A (CellActionSpace Mb n J N))
theorem dist_mv (g : CommutatorAmbientGroup n m J (ZMod N)) {c : ℕ} {Y : Setoid (CellActionSpace Mb n J N)}
    (h : Det c Y (Setoid.comap (affinePermOnPairs (ev Mb N) g).symm Y)) (h' : Det c Y (Setoid.comap (affinePermOnPairs (ev Mb N) g⁻¹).symm Y)) :
    dist (Ps.F Y) (A.mv (Ps.π (affinePermOnPairs (ev Mb N) g)) (Ps.F Y)) ≤ 2 * √(Real.log c) := by
  rw [Ps.mv]
  rw [map_inv] at h'
  exact Ps.det c _ _ h (det_symm _ h')
theorem move_s (hM : ∀ p, Mb p ∣ N) {ϱ : ℕ} (i : Bool × Fin m) (h : ϱ * Mb (i.1, i.2.castSucc) ≤ Mb (i.1, i.2.succ))
    (a : Fin n → ℤ) (ha : ∀ l, |a l| ≤ (ϱ : ℤ)) :
    dist (Ps.F (cK Mb n J N)) (A.mv (Ps.π (affinePermOnPairs (ev Mb N) (sG J i fun l => a l))) (Ps.F (cK Mb n J N))) ≤
      2 * √(Real.log (5 ^ card (Idx n m) : ℕ)) := by
  refine dist_mv Ps _ (det_s hM i h a ha) ?_
  have z : sG J i (0 : Fin n → ZMod N) = 1 := by
    have := affineElement_add (J := J) i (0 : Fin n → ZMod N) 0
    rw [add_zero] at this
    exact left_eq_mul.1 this
  have e : (sG J i fun l => (a l : ZMod N))⁻¹ = sG J i fun l => ((-a l : ℤ) : ZMod N) := by
    rw [inv_eq_iff_mul_eq_one, ← affineElement_add, ← z]
    congr 1; ext; simp
  rw [e]
  exact det_s hM i h (fun l => -a l) fun l => by rw [abs_neg]; exact ha l
theorem move_τ (hM : ∀ p, Mb p ∣ N) (k : Fin J × Idx n m) :
    dist (Ps.F (cK Mb n J N)) (A.mv (Ps.π (affinePermOnPairs (ev Mb N) (τG _ k))) (Ps.F (cK Mb n J N))) ≤
      2 * √(Real.log (5 ^ card (Idx n m) : ℕ)) := by
  have h₁ := det_τ (J := J) hM k 1 rfl
  have h₂ := det_τ (J := J) hM k (-1) rfl
  rw [Int.cast_one, one_smul] at h₁
  rw [Int.cast_neg, Int.cast_one, neg_smul, one_smul, ← tr_inv] at h₂
  exact dist_mv Ps _ h₁ h₂

theorem mv_boxSum (g : GG Name) (x : ℕ → A.M.F) (k : ℕ) : A.mv g (boxSum x k) = boxSum (fun i => A.mv g (x i)) k := by
  induction k with
  | zero => exact A.mv_zero g
  | succ k ih => rw [boxSum, boxSum, A.mv_box, ih]

theorem res_mulVec {R : Type} [Fintype R] {M : ℕ} (h : M ∣ N) (T : Matrix R R (ZMod N)) {x y : R → ZMod N}
    (e : (fun ρ => res M (x ρ)) = fun ρ => res M (y ρ)) :
    (fun ρ => res M ((T *ᵥ x) ρ)) = fun ρ => res M ((T *ᵥ y) ρ) := by
  funext ρ
  have e' := fun ρ => (res_eq_iff h).1 (congrFun e ρ)
  rw [res_eq_iff h]
  simp only [mulVec, dotProduct, map_sum, map_mul, e']
theorem res_mulVec_iff {R : Type} [Fintype R] [DecidableEq R] {M : ℕ} (h : M ∣ N) {T T' : Matrix R R (ZMod N)}
    (hT : T' * T = 1) {x y : R → ZMod N} : ((fun ρ => res M ((T *ᵥ x) ρ)) = fun ρ => res M ((T *ᵥ y) ρ)) ↔
    (fun ρ => res M (x ρ)) = fun ρ => res M (y ρ) :=
  ⟨fun e => by simpa only [mulVec_mulVec, hT, one_mulVec] using res_mulVec h T' e, res_mulVec h T⟩
theorem res_unit {M : ℕ} (h : M ∣ N) (u : (ZMod N)ˣ) {x y : ZMod N} :
    res M (u.1 * x) = res M (u.1 * y) ↔ res M x = res M y := by
  rw [res_eq_iff h, res_eq_iff h, map_mul, map_mul, (u.isUnit.map _).mul_right_inj]
end HeightLimitLattices.Stg
