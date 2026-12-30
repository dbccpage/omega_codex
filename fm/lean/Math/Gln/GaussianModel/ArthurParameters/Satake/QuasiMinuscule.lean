import Gln.GaussianModel.ArthurParameters.Satake.CentralModule
import Mathlib.Data.Matrix.ColumnRowPartitioned

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
open scoped Kronecker
variable {ι m n I : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I] {d : ℤ}
  {V : Rep C m} {W : Rep C n} {M : Mod C I} {β : C.Root}

def IsLong (β : C.Root) : Prop := ∀ α : C.Root, 2 ≤ α.wt ⬝ᵥ β.co → α = β

theorem IsLong.smul (h : IsLong β) (w : C.Weyl) : IsLong (w • β) := fun α le => inv_smul_eq_iff.1 (h _ (by simpa [Weyl.dot_co] using le))

theorem isLong_of_highest (h : β.IsHighest) : IsLong β := fun α le => by_contra fun ne => by have := h.le_one ne; omega

theorem ht_pos (p : β.Pos) : 0 < ht β.co := Fintype.sum_pos (lt_of_le_of_ne (Root.pos_iff_co.1 p) β.co_ne_zero.symm)

def rank (β : C.Root) : ℤ := ht β.co - if β.Pos then 1 else 0

theorem IsLong.rank (h : IsLong β) (i) : rank (C.s i • β) = rank β - (C.A i ⬝ᵥ β.co).sign := by
  by_cases e : β = C.simple i ∨ β = -C.simple i
  · obtain rfl | rfl := e <;> simp [Satake.rank] <;> rfl
  rw [not_or] at e
  have p : (C.s i • β).Pos ↔ β.Pos := ⟨not_imp_not.1 fun n => by simpa using (Root.neg_pos.2 n).smul (i := i) (mt neg_eq_iff_eq_neg.1 e.2), (·.smul e.1)⟩
  have a := mt (h (C.simple i)) (Ne.symm e.1); have b := mt (h (-C.simple i)) (Ne.symm e.2)
  simp [Satake.rank, p, Root.refl_co, -zsmul_eq_mul] at a b ⊢; grind

def Rep.IsSmall (V : Rep C m) : Prop := ∀ a, V.wt a = 0 ∨ ∃ (θ : C.Root) (w : C.Weyl), θ.IsHighest ∧ V.wt a = (w • θ).co

theorem Rep.IsSmall.dual (h : V.IsSmall) : V.dual.IsSmall := fun a => (h a).imp (by simp) fun ⟨θ, w, p, e⟩ => ⟨θ, w * θ.refl, p, by simp [e, mul_smul]⟩

namespace Level
variable (l : Level C)

theorem exists_raise {a} (pos : 0 < ht (V.wt a)) : Pi.single a 1 ∈ Submodule.span ℂ ((∑ i, V.e i).col '' {b | ht (V.wt a) = ht (V.wt b) + 1}) := by
  obtain ⟨c, hc⟩ := (vecMul_surjective_iff_isUnit (A := C.A.map ((↑) : ℤ → ℂ))).2 (by simp [isUnit_iff_isUnit_det, ← Int.cast_det, C.finite.det_pos.ne']) 1
  let E := ∑ i, V.e i; let F := ∑ i, c i • V.f i
  have lie : E * F - F * E = diagonal fun b => (ht (V.wt b) : ℂ) := by
    simp only [F, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, mul_smul_comm, smul_mul_assoc, ← smul_sub]
    simp only [E, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, V.lie]
    ext b b'; obtain rfl | e := eq_or_ne b b' <;> simp [Matrix.sum_apply, *]
    have := congr($hc ⬝ᵥ fun i => (V.wt b i : ℂ))
    rw [← dotProduct_mulVec] at this; simpa [dotProduct, mulVec, ht] using this
  have key (k : ℕ) : ∀ (j r : ℕ) (v : m → ℂ), (∀ b, ht (V.wt b) < j + k) → 0 < j → (∀ b, v b ≠ 0 → ht (V.wt b) = j) → v ᵥ* E ᵥ* F = -(r : ℂ) • v → v = 0 := by
    induction k with
    | zero => exact fun j r v lt _ h _ => funext fun b => by_contra fun ne => (lt b).ne (by simpa using h b ne)
    | succ k ih =>
      intro j r v lt pos h e
      have k : v ᵥ* F ᵥ* E = -((r + j : ℕ) : ℂ) • v := by
        have : v ᵥ* (E * F - F * E) = (j : ℂ) • v := by ext b; rw [lie, vecMul_diagonal]; by_cases z : v b = 0; simp [z]; simp [h b z, mul_comm]
        rw [vecMul_sub, ← vecMul_vecMul, ← vecMul_vecMul] at this; linear_combination (norm := module) e - this
      have := ih (j + 1) (r + j) (v ᵥ* F) (fun b => by have := lt b; omega) (by omega) (fun b ne => by
        obtain ⟨b', -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
        obtain ⟨i, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Matrix.sum_apply b' b _ fun i => c i • V.f i).symm.trans_ne (right_ne_zero_of_mul ne))
        have := h b' (left_ne_zero_of_mul ne); simp [V.wt_f i b' b (right_ne_zero_of_mul n)] at this; omega) (by rw [k, smul_vecMul])
      simpa [this, eq_comm, -Nat.cast_add, pos.ne'] using k
  by_contra no
  obtain ⟨f, ne, z⟩ := Submodule.exists_le_ker_of_notMem no
  obtain ⟨v, rfl⟩ := (dotProductEquiv ℂ m).surjective f
  obtain ⟨N, le⟩ := Finite.exists_le fun b => (ht (V.wt b)).toNat
  have := key N (ht (V.wt a)).toNat 0 (fun b => if ht (V.wt b) = ht (V.wt a) then v b else 0) (fun b => by have := le b; omega) (by omega) (by simp +contextual [pos.le]) (by
    rw [show _ ᵥ* E = 0 from funext fun b => ?_]; · simp
    by_cases e : ht (V.wt a) = ht (V.wt b) + 1
    · exact (Finset.sum_congr rfl fun c _ => mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun n => by simp [ht_e n, e])).trans (z (Submodule.subset_span ⟨b, e, rfl⟩))
    · exact Finset.sum_eq_zero fun c _ => mul_eq_zero.2 (or_iff_not_imp_right.2 fun n => by simp [ht_e n, Ne.symm e]))
  exact ne (by simpa using congrFun this a)

theorem exists_right (h : V.IsSmall) (a) (pos : 0 < ht (V.wt a)) : ∃ v ∈ (l.Z V).L (ht (V.wt a) - 1), l.op V *ᵥ v = Pi.single a 1 := by
  induction e : (ht (V.wt a)).toNat using Nat.strong_induction_on generalizing a with | _ k ih
  let S := ((l.Z V).L (ht (V.wt a) - 1)).map ((l.op V).mulVecLin.restrictScalars ℂ)
  rw [show Pi.single a 1 = (Algebra.linearMap ℂ (Frac ι)).compLeft m (Pi.single a 1) by ext; simp [Pi.single_apply]]
  refine (Submodule.span_le (p := S.comap ((Algebra.linearMap ℂ _).compLeft m))).2 ?_ (exists_raise pos)
  rintro _ ⟨b, k : _ = _, rfl⟩
  have p : l.op V *ᵥ Pi.single b 1 ∈ S := ⟨_, Obj.mem_free.2 fun c => by by_cases e : c = b <;> simp [e, k, one_mem_forms], rfl⟩
  have q : l.κ (V.wt b) • Pi.single b 1 ∈ S := by
    obtain z | ⟨θ, w, -, z⟩ := h b
    · simp [z]
    obtain ⟨v, m, e⟩ := ih _ (by omega) b (z ▸ ht_pos (by_contra fun n => by have := ht_pos (Root.neg_pos.2 n); rw [Root.neg_co, ← z, map_neg] at this; omega)) rfl
    exact ⟨_, (l.Z V).left (l.mem (V.wt b)) m, by simp [e]⟩
  refine Submodule.mem_comap.2 ?_
  convert add_mem p q; ext c; by_cases e : c = b <;> simp [op_apply, e]

theorem op_top (h : V.IsSmall) {θ : C.Root} (p : θ.IsHighest) {a} (e : V.wt a = θ.co) : l.op V *ᵥ Pi.single a 1 = -l.κ θ.co • Pi.single a 1 := by
  have z (i b) : V.e i b a = 0 := by_contra fun ne => by
    have k := V.wt_e i b a ne
    have : 2 ≤ θ.wt ⬝ᵥ V.wt b := by
      have := mt (Root.pairing_pos (α := θ) (β := -C.simple i)) (by simpa using p.nonneg (simple_pos i))
      simpa [k, e] using this
    obtain z | ⟨θ', w, q, z⟩ := h b
    · simp [z] at this
    simp [z, ← (isLong_of_highest q).smul w θ (z ▸ this), e, -Root.smul_co] at k
  ext b; by_cases k : b = a <;> simp [op_apply, Matrix.sum_apply, z, k, e]

theorem exists_top (h : V.IsSmall) (refl : ∀ α, ∃ n, IsRefl M α n) (S : l.Soergel M) {P} (hP : V.Maps V P) {θ : C.Root} (p : θ.IsHighest) {a b}
    (ea : V.wt a = θ.co) (eb : V.wt b = -θ.co) (na : P a a ≠ 0) (nb : P b b ≠ 0) :
    ∃ φ, IsMap (l.Z V) (l.Z V) (2 * ht θ.co - 1) φ ∧ l.Through ((l.Z V).tensor M) ((l.Z V).tensor M) (2 * ht θ.co - 1) (φ ⊗ₖ 1) ∧
      l.op V * (l.op V * φ) = -l.κ θ.co • (l.op V * φ) ∧ cst ι P * (l.op V * φ) * cst ι P ≠ 0 := by
  obtain ⟨v, mv, ev⟩ := l.exists_right h a (ea ▸ ht_pos p.pos)
  obtain ⟨u, mu, eu⟩ := l.exists_right h.dual b (by simpa [eb] using ht_pos p.pos)
  have ta := l.op_top h p ea
  have tb := l.op_top h.dual p (a := b) (by simp [eb])
  have t := l.isTwist V θ.refl
  let T (u : m → Frac ι) := fin θ.refl • (u ᵥ* l.twist V θ.refl)
  have act (u : m → Frac ι) (A : Matrix m m (Frac ι)) : (fin θ.refl • u) ᵥ* A = fin θ.refl • (u ᵥ* (fin θ.refl • A)) := by ext; simp [vecMul, dotProduct, Finset.smul_sum]
  have eT (u) : T u ᵥ* l.op V = -T (l.op V.dual *ᵥ u) := by simp only [T, act, vecMul_vecMul, ← t.comm, op_dual, neg_mulVec, mulVec_transpose, neg_vecMul, smul_neg, neg_neg]
  have mT {d u} (m : u ∈ (l.Z V.dual).L d) (c) : T u c ∈ forms ι (d + ht (V.wt c)) :=
    smul_mem_forms _ (sum_mem fun x _ => mul_mem_forms (Obj.mem_free.1 m x) (isHom_free.1 t.hom x c) (by simp))
  have single (V : Rep C m) (b) : Pi.single b 1 ∈ (l.Z V).L (ht (V.wt b)) := Obj.mem_free.2 fun c => by by_cases e : c = b <;> simp [e, one_mem_forms]
  have e₁ := eT u; have e₂ := eT (Pi.single b 1); have m₁ := mT mu; have m₂ := mT (single _ b)
  rw [eu] at e₁
  rw [tb, show T (-l.κ θ.co • Pi.single b 1) = l.κ θ.co • T (Pi.single b 1) by simp only [T, smul_vecMul]; ext; simp [l.smul, ← Root.smul_co]] at e₂
  have ne : T (Pi.single b 1) ᵥ* cst ι P ≠ 0 := fun z => nb <| by
    rw [act, act_cst, smul_eq_zero_iff_eq, vecMul_vecMul, ← (t.natural hP).eq] at z
    simpa [mul_assoc, twist_inv, -Root.refl_inv, -single_vecMul, single_one_vecMul _ (cst ι P)] using congr(($z ᵥ* (fin θ.refl • l.twist V θ.refl⁻¹)) b)
  generalize T u = u at *; generalize T (Pi.single b 1) = z at *
  simp only [Rep.dual_wt, eb, neg_neg] at m₁ m₂
  obtain ⟨c, c0, ratio⟩ := l.exists_ratio θ
  obtain ⟨A, B, hA, hB, one, -⟩ := IsRefl.exists_split (s := .inr ⟨θ, p⟩) (refl _).choose_spec l
  let E := Mod.central C (fun b : Bool => b.toNat) (.of fun y x => bif y then -l.κ θ.co * bif x then 1 else -(wt θ.wt)⁻¹ else 0)
  have S : l.Soergel (E.tensor M) := by simpa [one, E, Node.aff] using (S.cons _).via hA hB rfl
  have inv : l.κ θ.co * (wt θ.wt)⁻¹ = c • 1 := by simp [ratio]
  let α : Matrix m Bool (Frac ι) := .of fun y x => bif x then c⁻¹ • (Pi.single a 1 : m → Frac ι) y else v y
  let β : Matrix Bool m (Frac ι) := .of fun y x => bif y then c • u x else l.κ θ.co * u x - z x
  have hα : IsMap E (l.Z V) (ht θ.co - 1) α := ⟨(isHom_of_free fun _ => rfl).2 (Bool.forall_bool.2 ⟨by simpa [α, ea] using mv,
    Obj.congr (Submodule.smul_mem _ c⁻¹ (single V a)) (fun _ => rfl) (by simp [ea])⟩), by
      ext y (_ | _)
      · exact (congrFun ev y).trans (by simp [E, α, mul_apply, inv, c0])
      · exact (congrFun (mulVec_smul _ c⁻¹ _) y).trans (by erw [ta]; simp [E, α, mul_apply, mul_comm])⟩
  have hβ : IsMap (l.Z V) E (ht θ.co) β := ⟨isHom_free.2 (Bool.forall_bool.2 ⟨fun x => sub_mem (mul_mem_forms (l.mem _) (m₁ x) (by simp; ring)) (by simpa [add_comm] using m₂ x),
    fun x => Submodule.smul_mem _ c (by convert m₁ x using 2; simp; ring)⟩), by
      ext (_ | _) x
      · exact .symm ((congrFun (sub_vecMul _ (l.κ θ.co • u) z) x).trans (by simp [smul_vecMul, e₁, e₂, E, mul_apply]))
      · exact .symm ((congrFun (smul_vecMul c u _) x).trans (by simp [e₁, E, β, mul_apply, inv]; module))⟩
  have e : l.op V * (α * β) = -vecMulVec (Pi.single a 1) z := by
    rw [← Matrix.mul_assoc, show l.op V * α = _ from hα.2]; ext; simp [mul_apply, E, α, β, inv, c0, vecMulVec_apply]; ring
  refine ⟨α * β, hα.mul hβ, (S.via (hα.kron_one M) (hβ.kron_one M) rfl).congr (by simp [← mul_kronecker_mul]), ?_, ?_⟩
  · rw [e, mul_neg, mul_vecMulVec, ta, smul_vecMulVec, smul_neg]
  · rw [e, mul_neg, neg_mul, neg_ne_zero, mul_vecMulVec, vecMulVec_mul]
    exact vecMulVec_ne_zero (fun z => na (by simpa using congrFun z a)) ne

theorem through_minimal (h : V.IsSmall) (refl : ∀ α, ∃ n, IsRefl M α n) (S : l.Soergel M) {P} (min : V.IsMinimal P) :
    l.Through ((l.Z V).tensor M) ((l.Z V).tensor M) 0 (cst ι P ⊗ₖ 1) := by
  have hP := l.isMap_cst min.maps
  suffices ∃ φ, IsMap (l.Z V) (l.Z V) 0 φ ∧ l.Through ((l.Z V).tensor M) ((l.Z V).tensor M) 0 (φ ⊗ₖ 1) ∧ cst ι P * φ * cst ι P ≠ 0 by
    obtain ⟨φ, p, t, ne⟩ := this
    obtain ⟨A, a, rfl, -⟩ := exists_cst p le_rfl
    obtain ⟨c, e⟩ := min.scalar a
    have c0 : c ≠ 0 := by rintro rfl; simp [← cst_mul, e] at ne
    exact (((t.left (hP.kron_one M) rfl).right (hP.kron_one M) rfl).smul c⁻¹).congr (by simp [← mul_kronecker_mul, ← cst_mul, e, smul_kronecker, c0])
  by_cases! triv : ∀ a b, P a b ≠ 0 → V.wt a = 0
  · obtain ⟨a, b, ne⟩ : ∃ a b, P a b ≠ 0 := by simpa [← Matrix.ext_iff] using min.ne_zero
    have triv' (a b) (n : P a b ≠ 0) := (min.maps.wt n).symm.trans (triv a b n)
    have z : cst ι P * l.op V = 0 := by
      rw [← min.idem, cst_mul, mul_assoc, ← show l.op V * _ = _ * l.op V from hP.2]; ext y x
      refine Finset.sum_eq_zero fun c _ => (Finset.mul_sum ..).trans (Finset.sum_eq_zero fun c' _ => ?_)
      by_cases p : P y c = 0; simp [p]; by_cases q : P c' x = 0; simp [q]
      simp [l.tri V c c' (by rw [triv' _ _ p, triv _ _ q]), triv _ _ q]
    have m := isHom_free.1 hP.1
    have α : IsMap (.central C (0 : Unit → ℤ) 0) (l.Z V) 0 (.of fun y _ => cst ι P y b) :=
      ⟨isHom_free.2 fun y _ => by simpa [triv' a b ne] using m y b, by rw [Mod.central_op _ 0, Matrix.mul_zero]; ext y; exact congr($(hP.2.trans z) y b)⟩
    have β : IsMap (l.Z V) (.central C (0 : Unit → ℤ) 0) 0 (.of fun _ x => cst ι P a x) :=
      ⟨isHom_free.2 fun _ x => by simpa [triv a b ne] using m a x, by rw [Mod.central_op _ 0, Matrix.zero_mul]; ext _ x; exact congr($z.symm a x)⟩
    refine ⟨_, α.mul β, (Through.via (S.iso ⟨.unit _, by simp [Mod.tensor_op]⟩) (α.kron_one M) (β.kron_one M) rfl).congr (by simp [← mul_kronecker_mul]), fun e => ne ?_⟩
    rw [← Matrix.mul_assoc, Matrix.mul_assoc] at e
    have : ∑ _ : Unit, (cst ι P * cst ι P) a b * (cst ι P * cst ι P) a b = 0 := congr($e a b)
    simpa [← cst_mul, min.idem] using this
  obtain ⟨a, b, ne, n0⟩ := triv
  have mem (w : C.Weyl) : ∃ c, V.wt c = w.co (V.wt a) ∧ P c c ≠ 0 := by
    obtain ⟨r, e, z⟩ := exists_block_trace min.idem (V.wt · = V.wt a) fun _ _ n => by rw [min.maps.wt n]
    by_contra! no
    have := l.sum_weights min.maps w fun ν => if ν = w.co (V.wt a) then 1 else 0
    rw [eq_comm, Finset.sum_eq_zero (by simp +contextual [no])] at this
    exact ne (z.1 (by simpa [← Finset.sum_filter, ← Finset.sum_smul, e, eq_comm (a := (0 : Frac ι))] using this) a b rfl)
  obtain ⟨θ, w, p, e⟩ := (h a).resolve_left n0
  obtain ⟨⟨a, ea, na⟩, b, eb, nb⟩ := And.intro (mem w⁻¹) (mem (θ.refl * w⁻¹))
  rw [e, ← Root.smul_co] at ea eb
  obtain ⟨φ, hφ, t, eig, ne⟩ := l.exists_top h refl S min.maps p (by simpa using ea) (by simpa [mul_smul] using eb) na nb
  have dom : C.IsDominant θ.co := fun i => p.nonneg (simple_pos i)
  suffices ∀ (d : ℕ) (w : C.Weyl) φ (c : C.Root → Matrix m m (Frac ι)), rank (w • θ) - rank (-θ) = d → IsMap (l.Z V) (l.Z V) d φ →
      l.Through ((l.Z V).tensor M) ((l.Z V).tensor M) d (φ ⊗ₖ 1) → l.op V * (cst ι P * φ * cst ι P) = ∑ β, c β → (∀ β, l.op V * c β = -l.κ β.co • c β) →
      (∀ β, c β ≠ 0 → IsLong β ∧ rank (w • θ) ≤ rank β) → c (w • θ) ≠ 0 →
      ∃ φ, IsMap (l.Z V) (l.Z V) 0 φ ∧ l.Through ((l.Z V).tensor M) ((l.Z V).tensor M) 0 (φ ⊗ₖ 1) ∧ cst ι P * φ * cst ι P ≠ 0 by
    have pos := ht_pos p.pos
    have c (X) : l.op V * (cst ι P * X * cst ι P) = cst ι P * (l.op V * X) * cst ι P := by simp only [← mul_assoc, show l.op V * _ = _ * l.op V from hP.2]
    exact this (2 * ht θ.co - 1).toNat 1 φ (Pi.single θ (cst ι P * (l.op V * φ) * cst ι P)) (by simp [rank, p.pos]; omega) hφ.cast (t.congr rfl) (by simp [c])
      (fun β => by by_cases e : β = θ <;> simp [e, c, eig]) (by simp +contextual [Pi.single_apply, isLong_of_highest p]) (by simpa)
  clear! φ w
  intro d
  induction d with
  | zero =>
    refine fun w φ c _ hφ t sum eig _ ne => ⟨φ, hφ, t, fun z => ne ?_⟩
    exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 ((Module.End.eigenspaces_iSupIndep (LinearMap.mulLeft (Frac ι) (l.op V))).comp
      (neg_injective.comp (l.inj.comp Root.co_injective))) .univ c (fun β _ => Module.End.mem_eigenspace_iff.2 (eig β)) (by simp [← sum, z]) _ (by simp)
  | succ d ih =>
  intro w φ c deg hφ t sum eig supp ne
  obtain ⟨i, pos⟩ : ∃ i, 0 < C.A i ⬝ᵥ (w • θ).co := by
    by_contra! no
    have e : (w * θ.refl).co θ.co = (-(w • θ)).co := by rw [← Root.smul_co, mul_smul]; simp
    rw [neg_eq_iff_eq_neg.1 (Root.co_injective (e.symm.trans (dom.co_eq _ fun i => by rw [e]; simpa using no i)))] at deg; omega
  have step := ((isLong_of_highest p).smul w).rank i
  rw [Int.sign_eq_one_of_pos pos] at step
  have turn := l.isTurn V (C.simple i)
  have nat := ((l.isTwist V (C.s i)).natural min.maps).eq
  generalize l.twist V _ = n at turn nat
  obtain ⟨n', r⟩ := refl (C.simple i)
  have comm : l.op V * n = n * fin (C.s i) • l.op V := turn.comm
  have inv := mul_eq_one_comm.1 turn.invol
  let σ (X : Matrix m m (Frac ι)) := n * fin (C.s i) • X * fin (C.s i) • n
  have mul (X Y) : σ (X * Y) = σ X * σ Y := by simp only [σ, act_mul, mul_assoc, ← mul_assoc _ n, inv, one_mul]
  have op : σ (l.op V) = l.op V := by dsimp only [σ]; rw [← comm, mul_assoc, turn.invol, mul_one]
  have fix : σ (cst ι P) = cst ι P := by dsimp only [σ]; rw [act_cst, ← nat, mul_assoc, turn.invol, mul_one]
  refine ih (C.s i * w) ((wt (C.A i))⁻¹ • (φ - σ φ)) (fun β => (wt (C.A i))⁻¹ • (c β - σ (c (C.s i • β)))) (by rw [mul_smul]; omega) ⟨⟨fun _ _ _ => rfl, fun {j v} m => ?_⟩, ?_⟩
    (((IsRefl.tensor turn r).through t).congr ?_) ?_ (fun β => ?_) (fun β n => ?_) ?_
  · refine Obj.congr (add_mem (hφ.1.mem (turn.diff m)) (turn.diff (hφ.1.maps (turn.mem m)))) (congrFun ?_)
    simp [σ, mulVec_smul (wt _)⁻¹ (M := φ), smul_mulVec (wt _)⁻¹, mulVec_sub, sub_mulVec, mul_assoc]; module
  · have c : l.op V * φ = φ * l.op V := hφ.2
    have := congr(σ $c); simp only [mul, op] at this
    simp [mul_sub, sub_mul, c, this]
  · have act (A : Matrix m m (Frac ι)) (B : Matrix I I (Frac ι)) : fin (C.s i) • A ⊗ₖ B = (fin (C.s i) • A) ⊗ₖ (fin (C.s i) • B) := by ext; simp
    simp only [demazure, act, ← mul_kronecker_mul, act_one, mul_one, r.invol]; ext; simp [σ]; ring
  · have := congr(σ $sum); simp only [mul, op, fix] at this
    simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, sum, this, ← Finset.smul_sum, Finset.sum_sub_distrib]
    rw [(MulAction.bijective (C.s i)).sum_comp (σ <| c ·)]; simp [σ, Finset.smul_sum, Finset.mul_sum, Finset.sum_mul]
  · have := congr(σ $(eig (C.s i • β))); simp only [mul, op] at this
    rw [mul_smul_comm, mul_sub, eig, this]; simp [σ, l.smul, ← Weyl.mul_co]; module
  · rw [mul_smul]
    by_cases z : c β = 0
    · obtain ⟨a, b⟩ := supp (C.s i • β) fun e => by simp [z, e, σ] at n
      have := a.rank i; rw [Root.refl_refl] at this
      exact ⟨by simpa using a.smul (C.s i), by have := Int.sign_trichotomy (C.A i ⬝ᵥ (C.s i • β).co); omega⟩
    · exact (supp β z).imp_right (by omega)
  · rw [mul_smul, Root.refl_refl, show c (C.s i • w • θ) = 0 from of_not_not fun n => by have := (supp (C.s i • w • θ) n).2; omega]
    refine smul_ne_zero (inv_ne_zero (wt_ne_zero (C.simple i))) fun z => ne ?_
    simpa [σ, mul_assoc, inv, ← mul_assoc _ n, smul_eq_zero_iff_eq] using congr(fin (C.s i) • n * $z * n)

variable (V) in
structure Good : Prop where
  out {I : Type} [Fintype I] [DecidableEq I] (M : Mod C I) : (∀ α, ∃ n, IsRefl M α n) → l.Soergel M → l.Soergel ((l.Z V).tensor M)

theorem good_of_small (h : V.IsSmall) : l.Good V := .mk fun M refl S => by
  obtain ⟨L, e, k⟩ := (Rep.Maps.one (V := V)).exists_minimal (mul_one 1)
  refine Through.congr (i := 0) (A := cst ι L.sum ⊗ₖ 1) ?_ (by simp [e])
  clear e
  induction L with
  | nil => simpa using .zero
  | cons P L ih => simpa [add_kronecker] using (l.through_minimal h refl S (k P (by simp)).1).add (ih fun Q m => k Q (by simp [m]))

theorem good_unit : l.Good (.unit C) := l.good_of_small fun _ => .inl rfl

variable {l}

theorem Good.tensor (p : l.Good V) (q : l.Good W) : l.Good (V.tensor W) := .mk fun M refl S =>
  (p.out _ (fun α => ⟨_, .tensor (l.isTurn W α) (refl α).choose_spec⟩) (q.out M refl S)).iso (((l.iso_tensor V W).symm.tensor (.refl M)).trans (.assoc ..))

theorem Good.through (p : l.Good V) (refl : ∀ α, ∃ n, IsRefl M α n) (S : l.Soergel M) {A} (a : V.Maps W A) :
    l.Through ((l.Z W).tensor M) ((l.Z W).tensor M) 0 (cst ι (A * Aᴴ) ⊗ₖ 1) :=
  ((p.out M refl S).via ((l.isMap_cst a).kron_one M) ((l.isMap_cst a.adj).kron_one M) rfl).congr (by simp [← mul_kronecker_mul, cst_mul])

theorem Good.of_maps (p : l.Good V) {A} (a : V.Maps W A) (e : A * Aᴴ = 1) : l.Good W := .mk fun _ refl S => by simpa [e] using p.through refl S a

theorem Good.sum (p : l.Good V) (q : l.Good W) : l.Good (V.sum W) := .mk fun _ refl S =>
  ((p.through refl S (W := V.sum W) (A := fromRows 1 0) fun i => by simp [fromBlocks_mul_fromRows]).add
    (q.through refl S (A := fromRows 0 1) fun i => by simp [fromBlocks_mul_fromRows])).congr (by
      rw [← add_kronecker, ← map_add]; simp only [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols, fromBlocks_add]; simp)

end Level
end ArthurParameters.Satake
