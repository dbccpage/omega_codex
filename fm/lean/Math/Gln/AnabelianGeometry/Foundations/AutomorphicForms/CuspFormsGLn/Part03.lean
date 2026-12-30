import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HoweVectors.Part04
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

open Polynomial in
theorem sub_smul_mem_of_pow_sub_mem {M : Type} [AddCommGroup M] [Module Om M] [CharZero Om] [IsAlgClosed Om] (T : Module.End Om M) (Y : M → Prop) (Z : Submodule Om M) (c : Om)
    (hY : ∀ w (a : Om), Y w → Y (T w - a • w)) (hc : ∀ w (a : Om), Y w → T w - a • w ∈ Z → w ∉ Z → a = c) {n : ℕ} (hn : 0 < n) {w : M} (y : Y w)
    (c1 : c ^ n = 1) (e : (T ^ n) w - w ∈ Z) : T w - c • w ∈ Z := by
  have st : ∀ (p : Om[X]) a w, aeval T (p * (X - C a)) w = aeval T p (T w - a • w) := fun p a w => by
    rw [map_mul, Module.End.mul_apply]; simp
  have ind : ∀ s : Finset Om, c ∉ s → ∀ w, Y w → aeval T (∏ a ∈ s, (X - C a)) w ∈ Z → w ∈ Z := fun s => by
    induction s using Finset.induction_on with
    | empty => intro _ w _ h; simpa using h
    | insert a s ha ih =>
      intro hs w y h
      rw [Finset.prod_insert ha, mul_comm, st] at h
      rw [Finset.mem_insert, not_or] at hs
      exact by_contra fun H => hs.1 (hc w a y (ih hs.2 _ (hY w a y) h) H).symm
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Om n
  refine ind ((nthRootsFinset n (1 : Om)).erase c) (by simp) _ (hY w c y) ?_
  rw [← st, Finset.prod_erase_mul _ (fun a => X - C a) ((mem_nthRootsFinset hn _).2 c1), ← X_pow_sub_one_eq_prod hn hζ]
  simpa using e

def CyclicShiftMatrix (k : ℕ) (t : K) : Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
  Matrix.of fun a b => if (a : ℕ) + 1 = b then 1 else if a = Fin.last k ∧ b = 0 then t else 0

variable (t : K) (x : Matrix (Fin (k + 1)) (Fin (k + 1)) K)
theorem cyclicShiftMatrix_mul_castSucc (a : Fin k) (b) : (CyclicShiftMatrix k t * x) a.castSucc b = x a.succ b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a.succ]
  · simp [CyclicShiftMatrix]
  · intro j _ h
    have : ¬ (a : ℕ) + 1 = j := fun H => h (Fin.ext H.symm)
    simp [CyclicShiftMatrix, this, Fin.castSucc_ne_last]
  · simp
theorem cyclicShiftMatrix_mul_last (b) : (CyclicShiftMatrix k t * x) (Fin.last k) b = t * x 0 b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · simp [CyclicShiftMatrix]
  · intro j _ h
    have : ¬ k + 1 = j := j.2.ne'
    simp [CyclicShiftMatrix, this, h]
  · simp
theorem mul_cyclicShiftMatrix_succ (a) (b : Fin k) : (x * CyclicShiftMatrix k t) a b.succ = x a b.castSucc := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b.castSucc]
  · simp [CyclicShiftMatrix]
  · intro j _ h
    have : ¬ (j : ℕ) = b := fun H => h (Fin.ext H)
    simp [CyclicShiftMatrix, this]
  · simp
theorem mul_cyclicShiftMatrix_zero (a) : (x * CyclicShiftMatrix k t) a 0 = t * x a (Fin.last k) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last k)]
  · simp [CyclicShiftMatrix, mul_comm]
  · intro j _ h
    simp [CyclicShiftMatrix, h]
  · simp
theorem cyclicShiftMatrix_pow_apply (j : ℕ) (hj : j ≤ k + 1) (a b : Fin (k + 1)) :
    (CyclicShiftMatrix k t ^ j) a b = if (a : ℕ) + j = b then 1 else if (a : ℕ) + j = b + (k + 1) then t else 0 := by
  induction j generalizing a with
  | zero =>
    have : ¬ (a : ℕ) = b + (k + 1) := by omega
    simp [Matrix.one_apply, Fin.ext_iff, this]
  | succ j ih =>
    rw [pow_succ']
    induction a using Fin.lastCases with
    | last =>
      rw [cyclicShiftMatrix_mul_last, ih (by omega)]
      have := b.2
      rw [Fin.val_zero, Fin.val_last, if_neg (by omega : ¬ 0 + j = b + (k + 1)), if_neg (by omega : ¬ k + (j + 1) = b)]
      by_cases e : 0 + j = b
      · rw [if_pos e, if_pos (by omega), mul_one]
      · rw [if_neg e, if_neg (by omega), mul_zero]
    | cast a => rw [cyclicShiftMatrix_mul_castSucc, ih (by omega), Fin.val_succ, Fin.val_castSucc, add_assoc, add_comm 1]
theorem cyclicShiftMatrix_pow_succ_eq_smul_one : CyclicShiftMatrix k t ^ (k + 1) = t • 1 := by
  ext a b
  have : ¬ (a : ℕ) + (k + 1) = b := by omega
  simp [cyclicShiftMatrix_pow_apply t _ le_rfl, this, Matrix.one_apply, Fin.ext_iff]
variable {t}
theorem val_eq_cyclicShiftMatrix (h : t ≠ 0) : (be k t).val = CyclicShiftMatrix k t := by
  have : (CyclicShiftMatrix k t).det ≠ 0 := fun H => by
    have := congrArg Matrix.det (cyclicShiftMatrix_pow_succ_eq_smul_one (k := k) t)
    rw [Matrix.det_pow, H] at this
    exact pow_ne_zero (k + 1) h (by simpa using this.symm)
  exact congrArg Units.val (dif_pos this)
theorem mulSingle_cyclicShift_pow_mem_center (h : t ≠ 0) (v : P ka K) : (Pi.mulSingle v (be k t ^ (k + 1)) : Fam ka K (k + 1)) ∈ Subgroup.center _ := by
  refine Subgroup.mem_center_iff.2 fun g => funext fun V => ?_
  by_cases e : V = v
  · subst e
    apply Units.ext
    simp [val_eq_cyclicShiftMatrix h, cyclicShiftMatrix_pow_succ_eq_smul_one]
  · simp [e]
theorem sum_superdiagonal_eq_trace_cyclicShift_inv_mul (h0 : t ≠ 0) (h : GL (Fin (k + 1)) K) :
    (∑ i : Fin k, h.val i.castSucc i.succ) + (h.val - 1) (Fin.last k) 0 / t = ((be k t)⁻¹.val * (h.val - 1)).trace := by
  have e : h.val - 1 = CyclicShiftMatrix k t * ((be k t)⁻¹.val * (h.val - 1)) := by rw [← val_eq_cyclicShiftMatrix h0, ← mul_assoc, Units.mul_inv, one_mul]
  generalize (be k t)⁻¹.val * (h.val - 1) = m at e
  rw [Matrix.trace, Fin.sum_univ_succ, add_comm, e, cyclicShiftMatrix_mul_last, mul_div_cancel_left₀ _ h0]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [Matrix.diag, ← cyclicShiftMatrix_mul_castSucc t m, ← e, Matrix.sub_apply, Matrix.one_apply_ne (Fin.castSucc_lt_succ).ne, sub_zero]

theorem supercuspidalType_translate_cyclicShift {v : P ka K} {χ : AddChar K Om} {φ : Fam ka K (k + 1) → Om} (H : ScT False v t χ φ) :
    ScT False v t χ fun g => φ (g * Pi.mulSingle v (be k t)) := by
  refine ⟨H.1, H.2.1, H.2.2.1, fun g hg h hk hl _ => ?_⟩
  have v0 := B.Voc_unif_ne_zero v H.1
  have h0 : t ≠ 0 := fun e => v0 (by rw [e, map_zero])
  set h' := (be k t)⁻¹ * h * be k t with hh
  have e0 : h'.val - 1 = (be k t)⁻¹.val * (h.val - 1) * (be k t).val := by
    rw [mul_sub, sub_mul, mul_one, Units.inv_mul]; rfl
  have e : CyclicShiftMatrix k t * (h'.val - 1) = (h.val - 1) * CyclicShiftMatrix k t := by
    rw [e0, ← val_eq_cyclicShiftMatrix h0, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  have i0 : ∀ a b, v.1.valuation ((h.val - 1) a b) ≤ 1 := fun a b => by simpa using (cong_zero_of_mem_Kx hk).2 t H.1 a b
  have i1 := fun a b l => H.1.2 _ (hl a b l)
  have iw : Lo.InProUnipotentIwahori v.1 (Units.mk0 t h0) h' := fun a b => by
    refine dv_iff_valuation_le_zpow.2 ?_
    rw [Units.val_mk0]
    induction a using Fin.cases with
    | zero =>
      have := congrFun (congrFun e (Fin.last k)) b
      rw [cyclicShiftMatrix_mul_last] at this
      induction b using Fin.cases with
      | zero =>
        rw [mul_cyclicShiftMatrix_zero] at this
        rw [mul_left_cancel₀ h0 this, if_neg (lt_irrefl _), zpow_one]
        exact i1 _ _ le_rfl
      | succ b =>
        have l := i1 _ b.castSucc (Fin.le_last _)
        rw [← mul_cyclicShiftMatrix_succ t (h.val - 1), ← this, map_mul] at l
        rw [if_pos (Fin.succ_pos _), zpow_zero]
        exact (mul_le_iff_le_one_right (zero_lt_iff.2 v0)).1 l
    | succ a =>
      rw [← cyclicShiftMatrix_mul_castSucc t (h'.val - 1), e]
      induction b using Fin.cases with
      | zero =>
        rw [mul_cyclicShiftMatrix_zero, if_neg (Fin.not_lt_zero _), zpow_one, map_mul]
        exact mul_le_of_le_one_right' (i0 _ _)
      | succ b =>
        rw [mul_cyclicShiftMatrix_succ]
        split_ifs with l
        · rw [zpow_zero]; exact i0 _ _
        · rw [zpow_one]; exact i1 _ _ (by simpa using l)
  obtain ⟨k1, k2⟩ := mem_Kx_and_valuation_lt_one_of_iw (π := Units.mk0 t h0) H.1 iw
  have := H.2.2.2 _ (adelic_mul hg (adelic_mulSingle v (be k t))) h' k1 k2 False.elim
  rw [sum_superdiagonal_eq_trace_cyclicShift_inv_mul h0, e0, ← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, Units.mul_inv, one_mul, ← sum_superdiagonal_eq_trace_cyclicShift_inv_mul h0,
    mul_assoc g, ← Pi.mulSingle_mul, hh, ← mul_assoc, mul_inv_cancel_left, Pi.mulSingle_mul, ← mul_assoc] at this
  exact this

theorem heckeEigensystemProperty_of_lemmas : G0 → G1 → HoweMeanOnPartOfBadSet → ScL → HeckeEigensystemProperty := by
  intro g0 g1 hv sc ka K Om _ _ _ _ gen K0 om ψ k fr sq S v A t χ hsq hS
  obtain ⟨K1, om1, hW, hK⟩ := ((g1 ka K Om gen K0 om ψ k fr).2 (S.erase v)).1
  have fr1 : IsGlobalCharacterFrame ka K Om gen K1 om1 ψ := ⟨fr.1, fr.2.1, fr.2.2.1, fr.2.2.2.1, hW, fr.2.2.2.2.2⟩
  choose u hu using hW.2.2.1
  obtain ⟨pi, hpi⟩ : ∃ pi : P ka K → Kˣ, ∀ V, B.IsUnif V (pi V : K) :=
    ⟨fun V => Units.mk0 (u V) fun h => B.Voc_unif_ne_zero V (hu V) (by rw [h, map_zero]), hu⟩
  have := fr.2.2.1
  have := fr.2.2.2.1
  set β : Fam ka K (k + 1) := Pi.mulSingle v (be k t) with hβ
  have aβ : IsAdelicFamily β := adelic_mulSingle _ _
  let Q : (Fam ka K (k + 1) → Om) → Om → Prop := fun f a => Eig sq (sS S) f A ∧ ScT False v t χ f ∧ ∀ g, IsAdelicFamily g → f (g * β) = a * f g
  have nv := S.notMem_erase v
  have hq : ∀ f a, Q f a → ∃ m₀, ∀ m, m₀ ≤ m → ∃ f', Q f' a ∧ HoweAt om1 ψ pi (S.erase v) m f' := fun f a q => by
    obtain ⟨m₀, h⟩ := hv ka K Om gen K1 om1 ψ k fr1 sq pi _ S A f hpi hK (S.erase_subset v) q.1
    refine ⟨m₀, fun m hm => ?_⟩
    obtain ⟨f', e, o, s⟩ := h m hm
    exact ⟨f', ⟨e, ⟨q.2.1.1, q.2.1.2.1, q.2.1.2.2.1, fun g hg h a b c => translateSpan_apply_mul_mulSingle_eq_mul s nv (fun g hg => q.2.1.2.2.2 g hg h a b c) hg⟩,
      fun g hg => translateSpan_apply_mul_mulSingle_eq_mul s nv q.2.2 hg⟩, o⟩
  have un : ∀ f a f' a', Q f a → Q f' a' → a' = a := fun f a f' a' q q' => by
    obtain ⟨m, h⟩ := hq f a q
    obtain ⟨m', h'⟩ := hq f' a' q'
    obtain ⟨F, r, o⟩ := h (m + m' + 1) (by omega)
    obtain ⟨F', r', o'⟩ := h' (m + m' + 1) (by omega)
    have tr : ∀ F : Fam ka K (k + 1) → Om, ScT False v t χ F → ScT True v t χ F := fun F s =>
      ⟨s.1, s.2.1, s.2.2.1, fun g hg h a b _ => s.2.2.2 g hg h a b False.elim⟩
    obtain ⟨c, e⟩ := sc ka K Om gen K1 om1 ψ k fr1 sq pi _ v A _ t t χ F F' hsq hpi hK nv (by omega)
      (by rw [Finset.insert_erase hS]; exact r.1) (by rw [Finset.insert_erase hS]; exact r'.1) o o' (tr _ r.2.1) (tr _ r'.2.1)
    obtain ⟨-, -, ⟨g, hg, n⟩, -⟩ := r'.1
    apply mul_right_cancel₀ n
    rw [← r'.2.2 g hg, e _ (adelic_mul hg aβ), r.2.2 g hg, e g hg, mul_left_comm]
  have pe : ∀ f, Eig sq (sS S) f A → ScT False v t χ f → ∃ n, 0 < n ∧ ∀ j g, IsAdelicFamily g → f (g * β ^ (j * n)) = f g := fun f ⟨N, cf, _⟩ s => by
    obtain ⟨M, m1, z⟩ := cf.2.2.2.1
    have c := mulSingle_cyclicShift_pow_mem_center (k := k) (t := t) (fun e => B.Voc_unif_ne_zero v s.1 (by rw [e, map_zero])) v
    rw [Pi.mulSingle_pow, ← hβ] at c
    refine ⟨(k + 1) * M, by positivity, fun j g hg => ?_⟩
    rw [← mul_assoc, mul_comm j, pow_mul, pow_mul, Subgroup.mem_center_iff.1 (pow_mem (pow_mem c j) M)]
    exact z g _ hg (adelic_pow (adelic_pow aβ _) _) (pow_mem c j)
  obtain ⟨c, ⟨l, l0, cl⟩, hc⟩ : ∃ c : Om, (∃ l, 0 < l ∧ c ^ l = 1) ∧ ∀ f a, Q f a → a = c := by
    by_cases H : ∃ f a, Q f a
    · obtain ⟨f, a, q⟩ := H
      obtain ⟨n, n0, e⟩ := pe f q.1 q.2.1
      obtain ⟨-, -, ⟨g, hg, ne⟩, -⟩ := q.1
      have : ∀ j, f (g * β ^ j) = a ^ j * f g := fun j => by
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ, ← mul_assoc, q.2.2 _ (adelic_mul hg (adelic_pow aβ _)), ih]; ring
      exact ⟨a, ⟨1 * n, by omega, mul_right_cancel₀ ne (by rw [← this, e 1 g hg, one_mul])⟩, fun f' a' => un f a f' a' q⟩
    · exact ⟨1, ⟨1, one_pos, one_pow _⟩, fun f a q => (H ⟨f, a, q⟩).elim⟩
  refine ⟨c, isOfFinOrder_iff_pow_eq_one.2 ⟨l, l0, cl⟩, fun φ E s g hg => ?_⟩
  obtain ⟨n, n0, e⟩ := pe φ E s
  let T : Module.End Om (Fam ka K (k + 1) → Om) := LinearMap.funLeft Om Om (· * β)
  have tp : ∀ j (f : Fam ka K (k + 1) → Om) g, (T ^ j) f g = f (g * β ^ j) := fun j => by
    induction j with
    | zero => simp
    | succ j ih => intro f g; rw [pow_succ, Module.End.mul_apply, ih, pow_succ, ← mul_assoc]; rfl
  refine sub_eq_zero.1 (sub_smul_mem_of_pow_sub_mem T (fun f => IsHeckeEigenOrZero sq (sS S) A f ∧ ScT False v t χ f) (Submodule.pi {g | IsAdelicFamily g} fun _ => ⊥) c
    (fun w a y => ⟨?_, s.1, s.2.1, s.2.2.1, fun g hg h a b c => ?_⟩) (fun w a y z nz => hc w a ⟨?_, y.2, fun g hg => sub_eq_zero.1 (z g hg)⟩)
    (Nat.mul_pos l0 n0) (w := φ) ⟨E.imp fun N h => ⟨h.1, h.2.2⟩, s⟩ (by rw [pow_mul, cl, one_pow])
    (fun g hg => sub_eq_zero.2 ((tp _ _ _).trans (e l g hg))) g hg)
  · refine isHeckeEigenOrZero_of_mem_translateSpan (S := S) g0 g1 fr hpi (fun V hV => val_mem_sS_iff_mem.2 hV) y.1 (sub_mem ?_ (Submodule.smul_mem _ _ self_mem_translateSpan₂))
    exact Submodule.subset_span ⟨β, fun V hV => Pi.mulSingle_eq_of_ne (fun H : V = v => hV (H ▸ hS)) _, rfl⟩
  · have p := (supercuspidalType_translate_cyclicShift y.2).2.2.2 g hg h a b c
    show w _ - _ * w _ = _ * (w _ - _ * w _)
    rw [y.2.2.2.2 g hg h a b c]
    exact (congrArg (· - _) p).trans (by ring)
  · obtain ⟨N, cf, o⟩ := y.1
    exact ⟨N, cf, by_contra fun H => nz fun g hg => by_contra fun n => H ⟨g, hg, n⟩, o⟩
end PadicSections.G.FunctionFieldLanglands.B2
