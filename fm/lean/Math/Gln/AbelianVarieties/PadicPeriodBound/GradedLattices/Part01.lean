import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.WeightedIndependentSums
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.Basic

open Fintype Finset Matrix
open scoped NNReal
noncomputable section
namespace PeriodBoundGradedLattices.Ar
open AbcFoundations HCone Classical HeightLimitLattices HeightLimitLattices.Nm

theorem mod_mul_iff {a : ℕ} (ha : 0 < a) (b x y : ℕ) : x % (a * b) = y % (a * b) ↔ x % a = y % a ∧ x / a % b = y / a % b := by
  refine ⟨fun h => ?_, fun h => by rw [Nat.mod_mul, Nat.mod_mul, h.1, h.2]⟩
  have e : x % a = y % a := by rw [← Nat.mod_mul_right_mod x a b, h, Nat.mod_mul_right_mod]
  rw [Nat.mod_mul, Nat.mod_mul, e] at h
  exact ⟨e, Nat.eq_of_mul_eq_mul_left ha (Nat.add_left_cancel h)⟩
theorem gradedLattices_lemma1 {a l : ℕ} (ha : 0 < a) (hl : 0 < l) (x y : ℕ) : ∀ b, x % (a * l ^ b) = y % (a * l ^ b) ↔
    x % a = y % a ∧ ∀ i < b, x / a / l ^ i % l = y / a / l ^ i % l
  | 0 => by simp
  | b + 1 => by
    rw [pow_succ, ← mul_assoc, mod_mul_iff (by positivity), gradedLattices_lemma1 ha hl x y b, Nat.forall_lt_succ_right, and_assoc,
      Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]

variable {R : Type} [Fintype R] {N ρ Nf l I : ℕ} [NeZero N]
theorem mod_iff {d : ℕ} (h : d ∣ N) (u v : ZMod N) : u.val % d = v.val % d ↔ (d : ZMod N) ∣ u - v := by
  constructor
  · intro e
    have := map_dvd (Int.castRingHom (ZMod N)) (Nat.ModEq.dvd (Nat.ModEq.symm e))
    simpa using this
  · intro e
    have := map_dvd (ZMod.castHom h (ZMod d)) e
    rw [map_natCast, ZMod.natCast_self, zero_dvd_iff, map_sub, sub_eq_zero] at this
    rw [← ZMod.natCast_eq_natCast_iff', ZMod.natCast_val, ZMod.natCast_val]
    exact this
abbrev Fz (ρ : ℕ) (R : Type) (N : ℕ) := Fin ρ → R → ZMod N
abbrev zv (z : Fz ρ R N) (Z : R → ZMod N) (k : Fin ρ) : ZMod N := z k ⬝ᵥ Z
def loS (z : Fz ρ R N) (d : ℕ) : Setoid (R → ZMod N) := Setoid.ker fun Z k => (z k ⬝ᵥ Z).val % d
def oneS (f : R → ZMod N) (d : ℕ) : Setoid (R → ZMod N) := Setoid.ker fun Z => (f ⬝ᵥ Z).val % d
def hiS (f : R → ZMod N) (d : ℕ) : Setoid (R → ZMod N) := Setoid.ker fun Z => (f ⬝ᵥ Z).val / d
abbrev sp (z : Fz ρ R N) := Submodule.span (ZMod N) (Set.range z)
def Gd (Nf : ℕ) (z : Fz ρ R N) : Prop := ∀ y : Fin ρ → ZMod N, ∃ Z, ∀ k, z k ⬝ᵥ Z = Nf * y k
theorem oneS_iff {d : ℕ} (h : d ∣ N) (f Z Z' : R → ZMod N) : oneS f d Z Z' ↔ (d : ZMod N) ∣ f ⬝ᵥ (Z - Z') := by
  rw [dotProduct_sub]; exact mod_iff h _ _
theorem loS_iff {d : ℕ} (h : d ∣ N) (z : Fz ρ R N) (Z Z') : loS z d Z Z' ↔ ∀ f ∈ sp z, (d : ZMod N) ∣ f ⬝ᵥ (Z - Z') := by
  refine ⟨fun e f hf => ?_, fun e => funext fun k => (oneS_iff h _ _ _).2 (e _ (Submodule.subset_span ⟨k, rfl⟩))⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hf
  rw [sum_dotProduct]
  exact dvd_sum fun k _ => by
    rw [smul_dotProduct]
    exact Dvd.dvd.mul_left ((oneS_iff h _ _ _).1 (congrFun e k)) _
theorem loS_span {d : ℕ} (h : d ∣ N) {z z' : Fz ρ R N} (e : sp z = sp z') : loS z d = loS z' d :=
  Setoid.ext fun _ _ => by rw [loS_iff h, loS_iff h, e]
theorem near_eq {d : ℕ} (h : d * l ∣ N) (z : Fz ρ R N) (g) (a : Fin ρ → ZMod N) :
    loS z d ⊓ oneS (g + ∑ k', (l * a k') • z k') (d * l) = loS z d ⊓ oneS g (d * l) := Setoid.ext fun Z Z' => by
  refine and_congr_right fun e => ?_
  have := (loS_iff (Dvd.dvd.trans (Dvd.intro _ rfl) h) z Z Z').1 e _
    ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨a, rfl⟩)
  refine (oneS_iff h _ _ _).trans (Iff.trans ?_ (oneS_iff h _ _ _).symm)
  simp only [mul_smul, ← Finset.smul_sum, add_dotProduct, smul_dotProduct, smul_eq_mul]
  refine dvd_add_left ?_
  rw [Nat.cast_mul, mul_comm]
  exact mul_dvd_mul_left _ this
omit [NeZero N] in
theorem gradedLattices_lemma2 (hn : IsNilpotent (l : ZMod N)) {z : Fz ρ R N} (h : Gd Nf z) (k) (a : Fin ρ → ZMod N) :
    Gd Nf (Function.update z k (z k + ∑ k', (l * a k') • z k')) ∧
      sp (Function.update z k (z k + ∑ k', (l * a k') • z k')) = sp z := by
  obtain ⟨u, hu⟩ := (((Commute.all _ (a k)).isNilpotent_mul_right hn).isUnit_one_add).exists_left_inv
  refine ⟨fun y => ?_, le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)⟩
  · obtain ⟨Z, hZ⟩ := h (y - Pi.single k (u * ∑ k', l * a k' * y k'))
    refine ⟨Z, fun i => ?_⟩
    rcases eq_or_ne i k with rfl | e
    · simp only [Function.update_self, add_dotProduct, sum_dotProduct, smul_dotProduct, hZ, smul_eq_mul, Pi.sub_apply,
        Pi.single_apply, mul_sub, sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, if_true,
        mul_left_comm _ (Nf : ZMod N), ← mul_sum]
      linear_combination (-(Nf : ZMod N) * ∑ k', l * a k' * y k') * hu
    · rw [Function.update_of_ne e, hZ, Pi.sub_apply, Pi.single_eq_of_ne e, sub_zero]
  · rintro _ ⟨i, rfl⟩
    have m : ∀ i, z i ∈ sp z := fun i => Submodule.subset_span ⟨i, rfl⟩
    rw [Function.update_apply]
    split_ifs
    exacts [add_mem (m _) (sum_mem fun _ _ => Submodule.smul_mem _ _ (m _)), m _]
  · rintro _ ⟨i, rfl⟩
    generalize hz : Function.update z k (z k + ∑ k', (l * a k') • z k') = z'
    have m : ∀ i, i ≠ k → z i ∈ sp z' := fun i e => Submodule.subset_span ⟨i, by rw [← hz, Function.update_of_ne e]⟩
    rcases eq_or_ne i k with rfl | e
    · have : z i = u • (z' i - ∑ k' ∈ univ.erase i, (l * a k') • z k') := by
        rw [← hz, Function.update_self, ← add_sum_erase _ _ (mem_univ i), ← add_assoc, add_sub_cancel_right,
          ← one_smul (ZMod N) (z i), smul_smul, ← add_smul, smul_smul, mul_one, hu]
      rw [this]
      exact Submodule.smul_mem _ _ (sub_mem (Submodule.subset_span ⟨i, rfl⟩)
        (sum_mem fun _ b => Submodule.smul_mem _ _ (m _ (ne_of_mem_erase b))))
    · exact m i e

abbrev G0 (Nf : ℕ) (z : Fz ρ R N) := Set.range fun (Z : R → ZMod N) k => (z k ⬝ᵥ Z).val % Nf
def GT {ι : Type} (Γ : ι → Type) (Γ₀ Γ₁ : Type) {κ : Type} : ι ⊕ Option κ → Type
  | .inl k => Γ k
  | .inr none => Γ₀
  | .inr (some _) => Γ₁
instance {ι : Type} (Γ : ι → Type) (Γ₀ Γ₁ κ : Type) [∀ k, Fintype (Γ k)] [Fintype Γ₀] [Fintype Γ₁] :
    ∀ k : ι ⊕ Option κ, Fintype (GT Γ Γ₀ Γ₁ k)
  | .inl k => inferInstanceAs (Fintype (Γ k))
  | .inr none => ‹_›
  | .inr (some _) => ‹_›
variable {ι : Type} [Fintype ι] {Γ : ι → Type} [∀ k, Fintype (Γ k)] [NeZero l]
def bet (Nf l I : ℕ) [NeZero l] (z : Fz ρ R N) (y : (∀ k, Γ k) × Set.range (zv z)) :
    ∀ k : ι ⊕ Option (Fin ρ × Fin I), GT Γ (G0 Nf z) (Fin l) k
  | .inl k => y.1 k
  | .inr none => ⟨fun k => (y.2.1 k).val % Nf, let ⟨Z, e⟩ := y.2.2; ⟨Z, by rw [← e]⟩⟩
  | .inr (some p) => Fin.ofNat l ((y.2.1 p.1).val / Nf / l ^ p.2.1)
omit [Fintype ι] [∀ k, Fintype (Γ k)] in
theorem coneSystems_lemma3 (hN : N = Nf * l ^ I) {z : Fz ρ R N} (h : Gd Nf z) : Function.Bijective (bet (Γ := Γ) Nf l I z) := by
  have p : 0 < Nf := Nat.pos_of_mul_pos_right (hN ▸ NeZero.pos N)
  refine ⟨fun y y' e => Prod.ext (funext fun k => congrFun e (.inl k)) (Subtype.ext (funext fun k => ?_)), fun w => ?_⟩
  · have := (gradedLattices_lemma1 p (NeZero.pos l) (y.2.1 k).val (y'.2.1 k).val I).2 ⟨congrFun (congrArg Subtype.val (congrFun e (.inr none))) k,
      fun i hi => congrArg Fin.val (congrFun e (.inr (some (k, ⟨i, hi⟩))))⟩
    rw [← hN, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
    exact ZMod.val_injective _ this
  · obtain ⟨Z, hZ⟩ := (w (.inr none)).2
    let c : Fin ρ → Fin (l ^ I) := fun k => finFunctionFinEquiv fun i => w (.inr (some (k, i)))
    obtain ⟨Z', hZ'⟩ := h fun k => (c k : ℕ) - ((z k ⬝ᵥ Z).val / Nf : ℕ)
    have v : ∀ k, (zv z (Z + Z') k).val = (z k ⬝ᵥ Z).val % Nf + Nf * c k := fun k => by
      have a : z k ⬝ᵥ Z = (((z k ⬝ᵥ Z).val % Nf + Nf * ((z k ⬝ᵥ Z).val / Nf) : ℕ) : ZMod N) := by
        rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
      rw [← ZMod.val_cast_of_lt (n := N) (a := _ + _) (by
        have := Nat.mod_lt (z k ⬝ᵥ Z).val p
        have := Nat.mul_le_mul_left Nf (c k).2
        rw [Nat.mul_succ] at this
        omega), zv, dotProduct_add, hZ']
      rw [Nat.cast_add, Nat.cast_mul] at a ⊢
      exact congrArg _ (by linear_combination a)
    refine ⟨(fun k => w (.inl k), ⟨_, Z + Z', rfl⟩), funext ?_⟩
    rintro (k | _ | ⟨k, i⟩)
    · rfl
    · refine Subtype.ext (Eq.trans (funext fun k => ?_) hZ)
      change (zv z (Z + Z') k).val % Nf = _
      rw [v, Nat.add_mul_mod_self_left, Nat.mod_mod]
    · refine Fin.ext ?_
      change (zv z (Z + Z') k).val / Nf / l ^ i.1 % l = _
      rw [v, Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt (Nat.mod_lt _ p), zero_add, ← finFunctionFinEquiv_symm_apply_val]
      exact congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply _) i)

variable {F : Type} [Field F] (W : LeveledPartitionPartyModel F) {Ω : Type} [Fintype Ω] {K : Finset Name} (e : Wd K ≃ Ω) (p : Ω → R → ZMod N)
def FS (s : Setoid (R → ZMod N)) : W.M.F := W.F (LeveledPartitionParty.F (vr e (s.comap p)))
def TS (Nf l I : ℕ) (z : Fz ρ R N) : W.M.F := boxSum (fun b => FS W e p (loS z (Nf * l ^ b))) I
def Jb (ι : Type) (I : ℕ) (b : Fin ρ → ℕ) : Set (ι ⊕ Option (Fin ρ × Fin I)) :=
  {i | i = .inr none ∨ ∃ q : Fin ρ × Fin I, q.2 < b q.1 ∧ i = .inr (some q)}
def wt (ι : Type) (ρ I : ℕ) (i : ι ⊕ Option (Fin ρ × Fin I)) : ℕ := ((range I).filter fun b => i ∈ Jb ι I fun _ => b).card
abbrev prj (ι : Type) (ρ I : ℕ) : ι ⊕ Option (Fin ρ × Fin I) → ι ⊕ Option (Fin ρ) := Sum.map id (Option.map Prod.fst)
abbrev YY (Nf l I : ℕ) [NeZero l] (z : Fz ρ R N) (f : ∀ k, Ω → Γ k) (i) (ω : Ω) :=
  bet Nf l I z ((fun k => f k ω), Set.rangeFactorization (zv z) (p ω)) i

theorem rk1 [DecidableEq R] (hN : N = Nf * l ^ I) {z : Fz ρ R N} (h : Gd Nf z) (f : ∀ k, Ω → Γ k)
    (u : Unif fun ω => ((fun k => f k ω), Set.rangeFactorization (zv z) (p ω))) :
    TS W e p Nf l I z = W.F (wp (wt ι ρ I) (fun i => vr e (Setoid.ker (YY p Nf l I z f i))) univ) ∧
    (2 ≤ l → 2 ≤ I → 0 < ρ → 0 < nrm (TS W e p Nf l I z)) ∧
    (∀ k, FS W e p (hiS (z k) Nf) ⊞₂ TS W e p Nf l I z =
      boxSum (fun b => FS W e p (loS z (Nf * l ^ b) ⊓ oneS (z k) (Nf * l ^ b * l))) I) ∧
    ∃ Ψ : (ι ⊕ Option (Fin ρ) → ℝ≥0) → W.M.F, (∀ a b, Ψ (a + b) = Ψ a ⊞₂ Ψ b) ∧ (∀ (c : ℝ≥0) a, Ψ (c • a) = c • Ψ a) ∧
      (∀ a b, dist (Ψ a) (Ψ b) ^ 2 = ∑ k, Real.log (card (GT Γ (G0 Nf z) (Fin (l ^ I)) k)) * ((a k : ℝ) - b k) ^ 2) ∧
      (∀ a b (t : ℝ≥0), dist (Ψ a ⊞₂ t • TS W e p Nf l I z) (Ψ b ⊞₂ t • TS W e p Nf l I z) = dist (Ψ a) (Ψ b)) ∧
      (∀ J : Set ι, Ψ ((Sum.inl '' J).indicator 1) = W.F (LeveledPartitionParty.F (vr e (Setoid.ker fun ω (k : J) => f k ω)))) ∧
      Ψ (Pi.single (.inr none) 1) = FS W e p (loS z Nf) ∧ ∀ k, Ψ (Pi.single (.inr (some k)) 1) = FS W e p (hiS (z k) Nf) := by
  have p0 : 0 < Nf := Nat.pos_of_mul_pos_right (hN ▸ NeZero.pos N)
  have u' : Unif fun ω i => YY p Nf l I z f i ω := u.compP (unif_equiv (.ofBijective _ (coneSystems_lemma3 hN h)))
  obtain ⟨Ψ, ad, sm, ds, ind⟩ := flatV e W _ u'
  have ind' : ∀ (J : Set _) (s : Setoid Ω), (∀ ω ω', s ω ω' ↔ ∀ i ∈ J, YY p Nf l I z f i ω = YY p Nf l I z f i ω') →
      Ψ (J.indicator 1) = W.F (LeveledPartitionParty.F (vr e s)) := fun J s H => (ind J).trans (by
    congr 3
    exact Setoid.ext fun ω ω' => (funext_iff.trans Subtype.forall).trans (H ω ω').symm)
  have lo : ∀ (b : Fin ρ → ℕ) (s : Setoid (R → ZMod N)), (∀ k, b k ≤ I) → (∀ Z Z', s Z Z' ↔ ∀ k, oneS (z k) (Nf * l ^ b k) Z Z') →
      Ψ ((Jb ι I b).indicator 1) = FS W e p s := fun b s hb H => ind' _ _ fun ω ω' => (H _ _).trans (by
    refine (forall_congr' fun k => gradedLattices_lemma1 p0 (NeZero.pos l) _ _ _).trans ⟨fun x => ?_, fun x k => ⟨congrFun (congrArg Subtype.val
      (x _ (.inl rfl))) k, fun i hi => congrArg Fin.val (x _ (.inr ⟨(k, ⟨i, hi.trans_le (hb k)⟩), hi, rfl⟩))⟩⟩
    rintro _ (rfl | ⟨q, hq, rfl⟩)
    exacts [Subtype.ext (funext fun k => (x k).1), Fin.ext ((x _).2 _ hq)])
  have hi : ∀ k, Ψ ((Pi.single (.inr (some k)) 1 : _ → ℝ≥0) ∘ prj ι ρ I) = FS W e p (hiS (z k) Nf) := fun k => by
    refine (congrArg Ψ ?_).trans (ind' (Set.range fun i => .inr (some (k, i))) _ fun ω ω' => ?_)
    · funext i
      rcases i with i | _ | ⟨i, j⟩ <;> simp [Set.indicator_apply, Pi.single_apply, eq_comm]
    · have lt : ∀ x : ZMod N, x.val / Nf % (1 * l ^ I) = x.val / Nf := fun x => Nat.mod_eq_of_lt (by
        rw [one_mul, Nat.div_lt_iff_lt_mul p0, mul_comm, ← hN]; exact x.val_lt)
      have := gradedLattices_lemma1 one_pos (NeZero.pos l) ((z k ⬝ᵥ p ω).val / Nf) ((z k ⬝ᵥ p ω').val / Nf) I
      simp only [lt, Nat.mod_one, Nat.div_one, true_and] at this
      exact this.trans ⟨by rintro x _ ⟨i, rfl⟩; exact Fin.ext (x _ i.2), fun x i hi => congrArg Fin.val (x _ ⟨⟨i, hi⟩, rfl⟩)⟩
  have T₁ : TS W e p Nf l I z = Ψ (∑ b ∈ range I, (Jb ι I fun _ => b).indicator 1) := by
    rw [← chart_boxSum sm ad]
    exact boxSum_congr fun b hb => (lo _ _ (fun _ => hb.le) fun _ _ => funext_iff).symm
  have T₂ : TS W e p Nf l I z = Ψ fun i => wt ι ρ I i := T₁.trans (congrArg Ψ (funext fun i => by
    simp [wt, Set.indicator_apply]))
  refine ⟨T₂.trans (wp_flat e W _ u' _ Ψ ad sm fun i => (congrArg Ψ ?_).trans (ind' {i} _ fun _ _ => by simp)),
    fun a b c => ?_, fun k => ?_, fun a => Ψ (a ∘ prj ι ρ I), fun a b => ad _ _, fun c a => sm c _, fun a b => ?_,
    fun a b t => ?_, fun J => ?_, ?_, hi⟩
  · ext j; simp [Pi.single_apply, Set.indicator_apply]
  · refine lt_of_le_of_ne (nrm_nonneg _) fun x => ?_
    have := chart_nrm sm ds fun i => wt ι ρ I i
    rw [← T₂, ← x, zero_pow two_ne_zero, eq_comm, sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _)] at this
    refine (mul_pos (Real.log_pos ?_) (pow_pos ?_ 2)).ne' (this (.inr (some (⟨0, c⟩, ⟨0, by omega⟩))) (mem_univ _))
    · exact_mod_cast (show 1 < card (Fin l) by rw [Fintype.card_fin]; omega)
    · exact NNReal.coe_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 ⟨1, mem_filter.2 ⟨mem_range.2 b, Or.inr ⟨_, one_pos, rfl⟩⟩⟩))
  · rw [← hi, T₁, ← ad, boxSum_congr (y := fun b => Ψ ((Jb ι I fun i => if i = k then b + 1 else b).indicator 1))
      fun b hb => (lo _ _ (fun i => by split_ifs <;> omega) fun Z Z' => ?_).symm, chart_boxSum sm ad]
    · congr 1
      funext i
      rcases i with i | _ | ⟨i, j⟩
      · simp [Jb]
      · simp [Jb]
      · simp only [Jb, Pi.add_apply, Finset.sum_apply, Set.indicator_apply, Set.mem_setOf_eq, Sum.inr.injEq, Option.some.injEq,
          reduceCtorEq, false_or, exists_eq_right', Pi.one_apply, Function.comp, Sum.map_inr, Option.map_some, Pi.single_apply]
        split_ifs
        · refine (congrArg (· + _) (show (1 : ℝ≥0) = ∑ b ∈ range I, (if j.1 = b then 1 else 0) by simp)).trans ?_
          beta_reduce
          rw [← sum_add_distrib]
          exact sum_congr rfl fun b _ => by split_ifs <;> first | omega | simp
        · rw [zero_add]
    · refine ⟨fun x i => ?_, fun x => ⟨funext fun i => ?_, by have := x k; rwa [if_pos rfl, pow_succ, ← mul_assoc] at this⟩⟩
      · by_cases a : i = k
        · rw [if_pos a, a, pow_succ, ← mul_assoc]; exact x.2
        · rw [if_neg a]; exact congrFun x.1 i
      · have := x i
        by_cases a : i = k
        · rw [if_pos a, pow_succ, ← mul_assoc] at this
          exact ((mod_mul_iff (by have := NeZero.pos l; positivity) _ _ _).1 this).1
        · rwa [if_neg a] at this
  · have c₁ : ∀ q : Fin ρ × Fin I, card (GT Γ (G0 Nf z) (Fin l) (.inr (some q))) = l := fun _ => Fintype.card_fin _
    have c₂ : ∀ q : Fin ρ, card (GT Γ (G0 Nf z) (Fin (l ^ I)) (.inr (some q))) = l ^ I := fun _ => Fintype.card_fin _
    rw [ds]
    simp only [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type, c₁, c₂]
    refine congrArg₂ _ rfl (congrArg₂ _ rfl (sum_congr rfl fun k _ => ?_))
    simp [mul_assoc]
  · rw [T₂, ← sm, ← ad, ← ad, ← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, ds, ds]
    simp
  · refine (congrArg Ψ ?_).trans (ind' (Sum.inl '' J) _ fun ω ω' => (funext_iff.trans Subtype.forall).trans
      ⟨by rintro x _ ⟨i, hi, rfl⟩; exact x i hi, fun x i hi => x _ ⟨i, hi, rfl⟩⟩)
    funext i
    rcases i with i | i <;> simp [Set.indicator_apply]
  · refine (congrArg Ψ ?_).trans (lo 0 _ (fun _ => Nat.zero_le _) fun _ _ => funext_iff.trans (forall_congr' fun k => by
      rw [Pi.zero_apply, pow_zero, mul_one]; rfl))
    funext i
    rcases i with i | _ | i <;> simp [Jb]

end PeriodBoundGradedLattices.Ar
