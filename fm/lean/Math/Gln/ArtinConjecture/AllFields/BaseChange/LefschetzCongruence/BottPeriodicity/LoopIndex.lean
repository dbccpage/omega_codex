import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.BottPeriodicity.MatrixFunctions
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.BottPeriodicity.RieszProjector
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.BottPeriodicity.ProjectiveLineDisc
noncomputable section
namespace ArtinAllFields.ComplexKTheory.Bott
open Matrix unitInterval Filter Topology
variable {X Y n k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

@[fun_prop] theorem continuous_pen {T : X → Matrix n n ℂ} {z : X → Circle} (hT : Continuous T) (hz : Continuous z) :
    Continuous fun x => pen (T x) (z x) := continuous_const.add (((cont_circle.comp hz).sub continuous_const).smul hT)
@[simp] theorem pen_one_eq_one (T : Matrix n n ℂ) : pen T 1 = 1 := by simp [pen]
@[simp] theorem pen_zero_eq_one (z) : pen (0 : Matrix n n ℂ) z = 1 := by simp [pen]
theorem pen_fromBlocks (T : Matrix n n ℂ) (S : Matrix k k ℂ) (A z) :
    pen (fromBlocks T A 0 S) z = fromBlocks (pen T z) (((z : ℂ) - 1) • A) 0 (pen S z) := by
  rw [pen, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]; simp [pen]
theorem Hyp.blocks {T : Matrix n n ℂ} {S : Matrix k k ℂ} (h : Hyp T) (h' : Hyp S) (A) : Hyp (fromBlocks T A 0 S) := fun z => by
  rw [pen_fromBlocks]; exact isUnit_fromBlocks_zero₂₁.2 ⟨h z, h' z⟩
theorem pen_add_mul {T : Matrix k k ℂ} {B V : Matrix k n ℂ} {z : Circle} (h : pen T z * V = ((z : ℂ) - 1) • B) (C : Matrix n k ℂ) :
    pen (T + B * C) z = pen T z * (1 + V * C) := by
  rw [mul_add, ← Matrix.mul_assoc, h]; simp [pen, add_assoc]
theorem Hyp.add {T : Matrix k k ℂ} (hT : Hyp T) {B V : Matrix k n ℂ} {z : Circle} {C : Matrix n k ℂ} (h : pen T z * V = ((z : ℂ) - 1) • B)
    (u : IsUnit (1 + C * V)) : IsUnit (pen (T + B * C) z) := by
  rw [pen_add_mul h]
  exact (hT z).mul (by rwa [isUnit_iff_isUnit_det, det_one_add_mul_comm, ← isUnit_iff_isUnit_det])

structure Loop (u : X × Circle → Matrix n n ℂ) : Prop where
  cont : Continuous u
  unit : ∀ y, IsUnit (u y)
  base : ∀ x, u (x, 1) = 1

def Sys (w : X × Circle → Matrix n n ℂ) : Prop :=
  ∃ (k : Type) (_ : Fintype k) (_ : DecidableEq k) (T : C(X, Matrix k k ℂ)) (B : C(X, Matrix k n ℂ)) (C : C(X, Matrix n k ℂ))
    (V : C(X × Circle, Matrix k n ℂ)), (∀ x, Hyp (T x)) ∧ (∀ x z, pen (T x) z * V (x, z) = ((z : ℂ) - 1) • B x) ∧ ∀ y, w y = C y.1 * V y

namespace Sys
variable {w w' : X × Circle → Matrix n n ℂ}
theorem congr (h : Sys w) (e : ∀ y, w y = w' y) : Sys w' := funext e ▸ h
theorem left (h : Sys w) (A : X → Matrix n n ℂ) (hA : Continuous A) : Sys fun y => A y.1 * w y := by
  obtain ⟨k, _, _, T, B, C, V, h, e, f⟩ := h
  exact ⟨k, _, _, T, B, ⟨fun x => A x * C x, by fun_prop⟩, V, h, e, by simp [f, Matrix.mul_assoc]⟩
theorem add (h : Sys w) (h' : Sys w') : Sys (w + w') := by
  obtain ⟨k, _, _, T, B, C, V, h, e, f⟩ := h
  obtain ⟨k', _, _, T', B', C', V', h', e', f'⟩ := h'
  refine ⟨k ⊕ k', inferInstance, inferInstance, ⟨fun x => fromBlocks (T x) 0 0 (T' x), by fun_prop⟩, ⟨fun x => fromRows (B x) (B' x), by fun_prop⟩,
    ⟨fun x => fromCols (C x) (C' x), by fun_prop⟩, ⟨fun x => fromRows (V x) (V' x), by fun_prop⟩, fun x => (h x).blocks (h' x) _,
    fun x z => ?_, by simp [fromCols_mul_fromRows, f, f']⟩
  simp [pen_fromBlocks, fromBlocks_mul_fromRows, e, e']
  ext (i | i) j <;> simp
theorem mul (h : Sys w) (h' : Sys w') : Sys (w * w') := by
  obtain ⟨k, _, _, T, B, C, V, h, e, f⟩ := h
  obtain ⟨k', _, _, T', B', C', V', h', e', f'⟩ := h'
  refine ⟨k ⊕ k', inferInstance, inferInstance, ⟨fun x => fromBlocks (T x) (-(B x * C' x)) 0 (T' x), by fun_prop⟩, ⟨fun x => fromRows 0 (B' x), by fun_prop⟩,
    ⟨fun x => fromCols (C x) 0, by fun_prop⟩, ⟨fun y => fromRows (V y * C' y.1 * V' y) (V' y), by fun_prop⟩, fun x => (h x).blocks (h' x) _,
    fun x z => ?_, by simp [fromCols_mul_fromRows, f, f', Matrix.mul_assoc]⟩
  simp [pen_fromBlocks, fromBlocks_mul_fromRows, e, e', ← Matrix.mul_assoc]
  ext (i | i) j <;> simp
theorem var : Sys fun y : X × Circle => ((y.2 : ℂ) - 1) • (1 : Matrix n n ℂ) :=
  ⟨n, inferInstance, inferInstance, 0, 1, 1, ⟨fun y => ((y.2 : ℂ) - 1) • 1, by fun_prop⟩, fun _ => hyp_idem (by simp), by simp, by simp⟩
theorem var' : Sys fun y : X × Circle => (star (y.2 : ℂ) - 1) • (1 : Matrix n n ℂ) := by
  refine ⟨n, inferInstance, inferInstance, 1, -1, 1, ⟨fun y => (star (y.2 : ℂ) - 1) • 1, by fun_prop⟩, fun _ => hyp_idem (by simp), fun x z => ?_, by simp⟩
  simp [pen, sub_smul, smul_sub, smul_smul, Complex.mul_conj', Complex.conj_mul', Circle.norm_coe]
theorem zero : Sys (0 : X × Circle → Matrix n n ℂ) := (var.left 0 continuous_const).congr (by simp)

variable (X n) in
theorem dense [CompactSpace X] [T2Space X] : Dense {f : C(X × Circle, ℂ) | Sys fun y => (f y - f (y.1, 1)) • (1 : Matrix n n ℂ)} := by
  obtain ⟨Z, hZ⟩ : ∃ Z : C(X × Circle, ℂ), ∀ y, Z y = y.2 := ⟨⟨_, cont_circle.comp continuous_snd⟩, fun _ => rfl⟩
  let s : Set C(X × Circle, ℂ) := insert Z {f | ∀ y, f (y.1, 1) = f y}
  have := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (StarAlgebra.adjoin ℂ s) fun a b ne => by
    by_cases e : a.1 = b.1
    · exact ⟨Z, ⟨Z, StarAlgebra.subset_adjoin ℂ s (.inl rfl), rfl⟩, fun h => ne (Prod.ext e (Circle.ext (by rwa [hZ, hZ] at h)))⟩
    obtain ⟨f, (hf : Continuous f), h⟩ := separatesPoints_continuous_of_t35Space e
    exact ⟨_, ⟨⟨fun y => (f y.1 : ℂ), by fun_prop⟩, StarAlgebra.subset_adjoin ℂ s (.inr fun _ => rfl), rfl⟩, by simpa⟩
  refine Dense.mono (s₁ := (Algebra.adjoin ℂ (s ∪ star s) : Set _)) (fun f hf => ?_) fun f => this.ge (x := f) trivial
  change Sys _
  induction hf using Algebra.adjoin_induction with
  | mem f h =>
    obtain (rfl | h) | (h | h) := h
    · exact var.congr (by simp [hZ])
    · exact zero.congr fun y => by simp [h y]
    · obtain rfl := star_eq_iff_star_eq.1 h
      exact var'.congr (by simp [hZ])
    · exact zero.congr fun y => by simp [show f (y.1, 1) = f y from star_injective (h y)]
  | algebraMap c => exact zero.congr (by simp)
  | add f g _ _ hf hg => exact (hf.add hg).congr fun y => by simp; module
  | mul f g _ _ hf hg =>
    exact (((hf.mul hg).add (hf.left (fun x => g (x, 1) • 1) (by fun_prop))).add (hg.left (fun x => f (x, 1) • 1) (by fun_prop))).congr
      fun y => by simp; module
end Sys

theorem Loop.approx [CompactSpace X] [T2Space X] {u : X × Circle → Matrix n n ℂ} (h : Loop u) :
    ∃ w, Sys w ∧ ∀ (t : I) y, IsUnit (u y + (t.1 : ℂ) • (1 + w y - u y)) := by
  obtain ⟨W, hW, e⟩ : ∃ W : (n → n → C(X × Circle, ℂ)) × X × Circle → Matrix n n ℂ, Continuous W ∧
      ∀ F y i j, W (F, y) i j = F i j y - F i j (y.1, 1) :=
    ⟨fun a => of fun i j => a.1 i j a.2 - a.1 i j (a.2.1, 1), continuous_matrix fun i j => by simp only [of_apply]; fun_prop, fun _ _ _ _ => rfl⟩
  obtain ⟨F₀, h0⟩ : ∃ F, ∀ y, W (F, y) = u y - 1 := ⟨fun i j => mat h.1 i j, fun y => by ext; simp [e, h.3]⟩
  have := h.1
  have := (isCompact_univ (X := I × X × Circle)).eventually_forall_of_forall_eventually (x₀ := F₀)
    (P := fun F a => (u a.2 + (a.1.1 : ℂ) • (1 + W (F, a.2) - u a.2)).det ≠ 0) fun a _ =>
      (Continuous.continuousAt (by fun_prop)).eventually_ne (by simpa [h0, isUnit_iff_isUnit_det] using h.2 a.2)
  obtain ⟨F, hF, k⟩ := (dense_pi Set.univ fun (_ : n) _ => dense_pi Set.univ fun (_ : n) _ => Sys.dense X n).inter_nhds_nonempty this
  refine ⟨fun y => W (F, y), ?_, fun t y => (isUnit_iff_isUnit_det _).2 (k (t, y) trivial).isUnit⟩
  refine (Finset.sum_induction (s := Finset.univ) _ Sys (fun _ _ => Sys.add) Sys.zero fun (a : n × n) _ =>
    Sys.left (hF a.1 trivial a.2 trivial) (fun _ => single a.1 a.2 1) continuous_const).congr fun y => ?_
  rw [matrix_eq_sum_single (W (F, y))]
  simp [Fintype.sum_prod_type, e]

def idx (T : X → Matrix n n ℂ) : K X := kc fun x => riesz (T x)
theorem isIdempotentFamily_riesz {T : X → Matrix n n ℂ} (c : Continuous T) (h : ∀ x, Hyp (T x)) : IsIdempotentFamily fun x => riesz (T x) :=
  ⟨continuous_iff_continuousAt.2 fun x => (h x).continuousAt.comp c.continuousAt, fun _ => (riesz_spec _).1⟩
theorem IsIdempotentFamily.idx {e : X → Matrix n n ℂ} (h : IsIdempotentFamily e) : idx e = kc e := congrArg kc (funext fun x => riesz_idem (h.2 x))
variable [CompactSpace X]
theorem idx_ends (T : I × X → Matrix n n ℂ) (c : Continuous T) (h : ∀ x, Hyp (T x)) : (idx fun x => T (0, x)) = idx fun x => T (1, x) := by
  have := pull_ends (kc fun x => riesz (T x))
  rwa [(isIdempotentFamily_riesz c h).pull, (isIdempotentFamily_riesz c h).pull] at this
theorem idx_sum {e : X → Matrix n n ℂ} (he : IsIdempotentFamily e) {T : X → Matrix k k ℂ} (c : Continuous T) (h : ∀ x, Hyp (T x)) :
    (idx fun x => fromBlocks (e x) 0 0 (T x)) = kc e + idx T := by
  have p := isIdempotentFamily_riesz c h
  have := he.1
  have := idx_ends (fun y : I × X => fromBlocks (e y.2) 0 0 (T y.2 + (y.1.1 : ℂ) • ((⟨_, p.1⟩ : C(X, _)) y.2 - T y.2)))
    (by generalize ContinuousMap.mk _ p.1 = r; fun_prop) fun y => (hyp_idem (he.2 _)).blocks ((h _).segment _) _
  exact Eq.trans (by simpa using this) ((he.sum p).idx.trans (he.kc_fromBlocks p))

theorem kc_eq_of_homotopy [T2Space X] {e f : X → Matrix n n ℂ} (he : IsIdempotentFamily e) (hf : IsIdempotentFamily f) (u : (I × X) × Circle → Matrix n n ℂ) (hu : Loop u)
    (h0 : ∀ x z, u ((0, x), z) = pen (e x) z) (h1 : ∀ x z, u ((1, x), z) = pen (f x) z) : kc e = kc f := by
  obtain ⟨w, ⟨k, _, _, T, B, C, V, h, E, F⟩, s⟩ := hu.approx
  have key (i : I) (e : X → Matrix n n ℂ) (he : IsIdempotentFamily e) (hi : ∀ x z, u ((i, x), z) = pen (e x) z) :
      kc e + (idx fun x => T (i, x)) = idx fun x => fromBlocks (0 : Matrix n n ℂ) 0 0 (T (i, x) + B (i, x) * C (i, x)) := by
    have := he.1
    rw [← idx_sum he (by fun_prop) fun _ => h _]
    have := idx_ends (fun y : I × X => fromBlocks 0 0 0 (T (i, y.2)) +
      fromRows ((√(1 - y.1.1) : ℂ) • (1 : Matrix n n ℂ)) ((√y.1.1 : ℂ) • B (i, y.2)) *
        fromCols ((√(1 - y.1.1) : ℂ) • e y.2) ((√y.1.1 : ℂ) • C (i, y.2))) (by fun_prop) fun ⟨t, x⟩ z => by
      refine ((hyp_idem (mul_zero (0 : Matrix n n ℂ))).blocks (h _) _).add
        (V := fromRows (((z : ℂ) - 1) • (√(1 - t.1) : ℂ) • (1 : Matrix n n ℂ)) ((√t.1 : ℂ) • V ((i, x), z))) ?_ ?_
      · simp only [pen_fromBlocks, fromBlocks_mul_fromRows, Matrix.mul_smul, E]
        ext (i | i) j <;> simp; ring
      · have a : (√t.1 : ℂ) * √t.1 = t.1 := mod_cast Real.mul_self_sqrt t.2.1
        have b : (√(1 - t.1) : ℂ) * √(1 - t.1) = 1 - t.1 := mod_cast Real.mul_self_sqrt (sub_nonneg.2 t.2.2)
        convert s t ((i, x), z) using 1
        simp only [fromCols_mul_fromRows, hi, F, pen, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_assoc, a, b, mul_one]
        module
    simp only [fromRows_mul_fromCols, fromBlocks_add] at this
    simpa using this
  have a := idx_ends T T.2 h
  have b := idx_ends (fun y => fromBlocks (0 : Matrix n n ℂ) 0 0 (T y + B y * C y)) (by fun_prop) fun y =>
    (hyp_idem (by simp)).blocks (fun z => (h y).add (E y z) (by simpa [F] using s 1 (y, z))) _
  linear_combination key 0 e he h0 - key 1 f hf h1 - a + b
end ArtinAllFields.ComplexKTheory.Bott
