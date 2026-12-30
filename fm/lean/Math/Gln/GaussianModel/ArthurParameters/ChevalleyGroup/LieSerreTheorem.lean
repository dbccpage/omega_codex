import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.Torus
import Mathlib.Algebra.Ring.Action.ConjAct

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
variable {μ c : ι → ℤ} {X Y : Matrix n n ℚ} {α : C.Root} {T T' : Triple n}

def part (μ : ι → ℤ) : Matrix n n R →ₗ[R] Matrix n n R where
  toFun X := of fun a b => if G.wt a - G.wt b = μ then X a b else 0
  map_add' _ _ := by ext; simp [ite_add_ite]
  map_smul' _ _ := by ext; simp

theorem part_apply (X : Matrix n n R) (a b) : G.part μ X a b = if G.wt a - G.wt b = μ then X a b else 0 := rfl

theorem part_eq {X : Matrix n n R} (h : Homog G.wt c X) : G.part μ X = if c = μ then X else 0 := by
  ext a b
  have := h a b
  rw [part_apply]; split_ifs <;> simp_all; grind

namespace Lie
def ad (X : Matrix n n ℚ) : Module.End ℚ (Matrix n n ℚ) := LinearMap.mulLeft ℚ X + LinearMap.mulRight ℚ (-X)

theorem ad_apply : ad X Y = X * Y - Y * X := by simp [ad, sub_eq_add_neg]

def H (ν : ι → ℤ) : Matrix n n ℚ := diagonal fun a => (G.wt a ⬝ᵥ ν : ℤ)

theorem ad_H (h : Homog G.wt μ X) (ν) : ad X (H G ν) = -(μ ⬝ᵥ ν : ℤ) • X := by
  rw [neg_smul, ← Homog.lie (d := (G.wt · ⬝ᵥ ν)) fun a b ne => by simp [← h a b ne], ad_apply, neg_sub]; rfl

inductive Up : (ι → ℤ) → Matrix n n ℚ → Prop
  | h (ν) : Up 0 (H G ν)
  | e (i) {c X} : Up c X → Up (Pi.single i 1 + c) (ad (intMap ℚ (G.e i)) X)

variable {G}
theorem Up.nonneg (h : Up G c X) : 0 ≤ c := by induction h <;> simp [add_nonneg, *]

theorem Up.homog (h : Up G c X) : Homog G.wt (c ᵥ* C.A) X := by
  induction h with
  | h => rw [zero_vecMul]; exact .diagonal _
  | e i _ ih =>
    have e := (G.homog_e i).map (Int.castRingHom ℚ)
    rw [ad_apply, add_vecMul, single_one_vecMul]
    exact (e.mul ih).sub (by rw [add_comm]; exact ih.mul e)

theorem Up.simple (h : Up G c X) {i} (z : ∀ j ≠ i, c j = 0) : (c i = 0 ∧ ∃ ν, X = H G ν) ∨ X = 0 ∨ c i = 1 ∧ ∃ q : ℤ, X = q • intMap ℚ (G.e i) := by
  induction h with
  | h ν => exact .inl ⟨rfl, ν, rfl⟩
  | @e j c X h ih =>
    obtain rfl : j = i := by_contra fun ne => by have p := z j ne; have q := h.nonneg j; simp at p q; omega
    obtain ⟨e, ν, rfl⟩ | rfl | ⟨-, q, rfl⟩ := ih fun k ne => by simpa [ne] using z k ne
    · exact .inr (.inr ⟨by simp [e], _, ad_H G ((G.homog_e j).map (Int.castRingHom ℚ)) ν⟩)
    · simp
    · rw [map_zsmul]; simp [ad_apply]

variable (G)
def borel : Submodule ℚ (Matrix n n ℚ) := .span ℚ {X | ∃ c, Up G c X}
def algebra : Submodule ℚ (Matrix n n ℚ) := borel G ⊔ borel G.symm

theorem algebra_symm : algebra G.symm = algebra G := by simp [algebra, sup_comm]
theorem H_mem (ν) : H G ν ∈ borel G := Submodule.subset_span ⟨_, .h ν⟩

theorem ad_e_borel (i) : borel G ≤ (borel G).comap (ad (intMap ℚ (G.e i))) :=
  Submodule.span_le.2 fun _ ⟨_, h⟩ => Submodule.subset_span ⟨_, h.e i⟩

theorem e_mem (i) : intMap ℚ (G.e i) ∈ borel G := by
  have := (borel G).smul_mem (-2⁻¹) (ad_e_borel G i (H_mem G (Pi.single i 1)))
  rw [ad_H G (X := intMap ℚ _) ((G.homog_e i).map (Int.castRingHom ℚ))] at this
  convert this using 1; simp; module

theorem ad_f_up (j) (h : Up G c X) : ∃ q : ℤ, ad (intMap ℚ (G.f j)) X - q • intMap ℚ (G.f j) ∈ borel G := by
  induction h with
  | h ν => exact ⟨_, by rw [ad_H G (X := intMap ℚ _) ((G.homog_f j).map (Int.castRingHom ℚ)), sub_self]; exact zero_mem _⟩
  | @e i c X h ih =>
    obtain ⟨q, m⟩ := ih
    obtain ⟨ν, e⟩ : ∃ ν, ad (intMap ℚ (G.e i)) (intMap ℚ (G.f j)) = H G ν := by
      use if i = j then Pi.single i 1 else 0
      simp only [ad_apply, ← map_mul, ← map_sub, G.lie, H]
      split_ifs <;> simp [intMap]
    have p : ad X (H G ν) ∈ borel G := ad_H G h.homog ν ▸ zsmul_mem (Submodule.subset_span (by exact ⟨c, h⟩)) _
    use 0
    convert add_mem (add_mem (show _ ∈ borel G from ad_e_borel G i m) (zsmul_mem (H_mem G ν) q)) p using 1
    simp only [← e, ad_apply]; noncomm_ring; module

theorem ad_f_mem (j) : algebra G ≤ (algebra G).comap (ad (intMap ℚ (G.f j))) := by
  refine sup_le (Submodule.span_le.2 fun X ⟨c, h⟩ => ?_) fun X h => Submodule.mem_sup_right (ad_e_borel G.symm j h)
  obtain ⟨q, m⟩ := ad_f_up G j h
  exact Submodule.mem_sup.2 ⟨_, m, _, zsmul_mem (e_mem G.symm j) q, sub_add_cancel _ _⟩

theorem exp_f_mem (j) (q : ℚ) (h : X ∈ algebra G) : exp (G.f j) q * X * exp (G.f j) (-q) ∈ algebra G := by
  have d : Divided (G.f j) := (G.simpleTriple j).divided_f
  rw [d.exp_eq, d.exp_eq, neg_smul, ← exp_ad ((d.nil.map _).smul q), IsNilpotent.exp, LinearMap.sum_apply]
  refine sum_mem fun k _ => Submodule.smul_mem _ _ (Module.End.pow_apply_mem_of_forall_mem k (fun Y h => ?_) _ h)
  simpa [ad] using (algebra G).smul_mem q (ad_f_mem G j h)

theorem conj_mem {g} (m : g ∈ G.points ℚ) (h : X ∈ algebra G) : g.1 * X * g⁻¹.1 ∈ algebra G := by
  have key (G : Chevalley C n) (i q) (g : GL n ℚ) (e : g.1 = exp (G.f i) q) {X} (h : X ∈ algebra G) :
      g.1 * X * g⁻¹.1 ∈ algebra G ∧ g⁻¹.1 * X * g.1 ∈ algebra G := by
    obtain rfl : g = (G.simpleTriple i).symm.x q := Units.ext e
    exact ⟨exp_f_mem G i q h, by have := exp_f_mem G i (-q) h; rwa [neg_neg] at this⟩
  induction m using Subgroup.closure_induction'' generalizing X with
  | mem g m =>
    obtain ⟨i, q, e | e⟩ := m
    exacts [by rw [← algebra_symm] at h ⊢; exact (key G.symm i q g e h).1, (key G i q g e h).1]
  | inv_mem g m =>
    obtain ⟨i, q, e | e⟩ := m
    exacts [by rw [← algebra_symm] at h ⊢; exact (key G.symm i q g e h).2, (key G i q g e h).2]
  | one => simpa
  | mul g k _ _ p q => simpa only [_root_.mul_inv_rev, Units.val_mul, mul_assoc] using p (q h)

structure IsVec (μ : ι → ℤ) (X : Matrix n n ℚ) : Prop where
  mem : X ∈ algebra G
  homog : Homog G.wt μ X

variable {G}
theorem part_mem (V : Submodule ℚ (Matrix n n ℚ)) (p : ∀ c X, Up G c X → c ᵥ* C.A = μ → X ∈ V)
    (q : ∀ c X, Up G.symm c X → (-c) ᵥ* C.A = μ → X ∈ V) (h : X ∈ algebra G) : G.part μ X ∈ V := by
  refine (sup_le (Submodule.span_le.2 fun X ⟨c, h⟩ => ?_) (Submodule.span_le.2 fun X ⟨c, h⟩ => ?_) : borel G ⊔ borel G.symm ≤ V.comap (G.part μ)) h
  · rw [SetLike.mem_coe, Submodule.mem_comap, G.part_eq h.homog]
    split_ifs with e; exacts [p c X h e, zero_mem V]
  · rw [SetLike.mem_coe, Submodule.mem_comap, G.part_eq (c := (-c) ᵥ* C.A) fun a b ne => by rw [neg_vecMul, ← h.homog a b ne]; simp [symm]; abel]
    split_ifs with e; exacts [q c X h e, zero_mem V]

theorem isVec_part (h : X ∈ algebra G) (μ) : IsVec G μ (G.part μ X) :=
  ⟨part_mem _ (fun c _ h _ => Submodule.mem_sup_left (Submodule.subset_span ⟨c, h⟩))
    (fun c _ h _ => Submodule.mem_sup_right (Submodule.subset_span ⟨c, h⟩)) h, fun a b => by simp +contextual [part_apply]⟩

namespace IsVec
theorem conj (h : IsVec G μ X) (i) : IsVec G ((C.s i).wt μ) ((G.N i).1 * X * (G.N i)⁻¹.1) :=
  have m : (G.simpleTriple i).x 1 ∈ G.points ℚ := Subgroup.subset_closure ⟨i, _, .inl rfl⟩
  ⟨conj_mem G (mul_mem (mul_mem m (Subgroup.subset_closure ⟨i, _, .inr rfl⟩)) m) h.1, (G.moves_N i).conj (G.moves_N_inv i) h.2⟩

theorem signs (h : IsVec G μ X) (ne : X ≠ 0) : ∃ c, c ᵥ* C.A = μ ∧ (0 ≤ c ∨ c ≤ 0) := by_contra fun no => ne <| by
  simpa [G.part_eq h.2] using part_mem (μ := μ) ⊥ (fun c _ h e => (no ⟨c, e, .inl h.nonneg⟩).elim)
    (fun c _ h e => (no ⟨-c, e, .inr (neg_nonpos.2 h.nonneg)⟩).elim) h.1

theorem simple (h : IsVec G (c ᵥ* C.A) X) {i} (p : 0 < c i) (z : ∀ j ≠ i, c j = 0) :
    X ∈ Submodule.span ℚ {Y | c i = 1 ∧ Y = intMap ℚ (G.e i)} := by
  rw [← (G.part_eq h.2).trans (if_pos rfl)]
  refine part_mem _ (fun d Y u e => ?_) (fun d Y u e => ?_) h.1 <;> obtain rfl := C.vecMul_injective e
  · obtain ⟨e, -⟩ | rfl | ⟨e, q, rfl⟩ := u.simple z
    exacts [by omega, zero_mem _, zsmul_mem (Submodule.subset_span (by exact ⟨e, rfl⟩)) q]
  · exact (p.not_ge (neg_nonpos.2 (u.nonneg i))).elim

variable (G) in
theorem exists_weyl (w : C.Weyl) : ∃ φ : Module.End ℚ (Matrix n n ℚ), Function.Injective φ ∧ ∀ {μ X}, IsVec G μ X → IsVec G (w.wt μ) (φ X) := by
  induction w using Weyl.induction with
  | one => exact ⟨1, fun _ _ => id, id⟩
  | step i w ih =>
    obtain ⟨φ, inj, h⟩ := ih
    exact ⟨LinearMap.mulRight ℚ (G.N i)⁻¹.1 ∘ₗ LinearMap.mulLeft ℚ (G.N i).1 ∘ₗ φ,
      fun _ _ e => inj ((Units.mul_right_inj _).1 ((Units.mul_left_inj _).1 e)), fun v => (h v).conj i⟩

theorem root_of_nonneg (h : IsVec G (c ᵥ* C.A) X) (ne : X ≠ 0) (p : 0 ≤ c) (c0 : c ≠ 0) : ∃ α : C.Root, α.wt = c ᵥ* C.A := by
  induction e : (1 ⬝ᵥ c).toNat using Nat.strong_induction_on generalizing c X with | _ k ih
  obtain ⟨i, ci, pos⟩ := exists_apply_pos (C := C) p c0
  by_cases! z : ∀ j ≠ i, c j = 0
  · have : c i = 1 := by_contra fun no => ne (by simpa [no] using h.simple ci z)
    obtain rfl : c = Pi.single i 1 := by ext j; by_cases e : j = i <;> simp [e, z, this]
    exact ⟨C.simple i, by simp; rfl⟩
  obtain ⟨j, ji, cj⟩ := z
  set d := c - (c ᵥ* C.A) i • Pi.single i 1
  have dj : d j = c j := by simp [d, ji]
  have f : (C.s i).wt (c ᵥ* C.A) = d ᵥ* C.A := by simp [d, Root.refl_wt, sub_vecMul, smul_vecMul]; rfl
  have v := f ▸ h.conj i
  have ne : (G.N i).1 * X * (G.N i)⁻¹.1 ≠ 0 := by simpa only [ne_eq, Units.mul_left_eq_zero, Units.mul_right_eq_zero]
  obtain ⟨d', e', s⟩ := v.signs ne
  rw [C.vecMul_injective e'] at s
  have q := s.resolve_right fun l => cj (le_antisymm (dj ▸ l j) (p j))
  have l : 0 ≤ 1 ⬝ᵥ d := Finset.sum_nonneg fun j _ => by simpa using q j
  have : 1 ⬝ᵥ d = 1 ⬝ᵥ c - (c ᵥ* C.A) i := by simp [d]
  obtain ⟨α, a⟩ := ih _ (by omega) v ne q (fun e => cj (by simp [← dj, e])) rfl
  exact ⟨(C.s i)⁻¹ • α, by rw [Root.smul_wt, a, ← f, Weyl.inv_wt_wt]⟩

theorem root (h : IsVec G μ X) (ne : X ≠ 0) (μ0 : μ ≠ 0) : ∃ α : C.Root, α.wt = μ := by
  obtain ⟨c, rfl, p | p⟩ := h.signs ne
  · exact h.root_of_nonneg ne p fun e => by simp [e] at μ0
  have v : IsVec G.symm ((-c) ᵥ* C.A) X := ⟨algebra_symm G ▸ h.1, fun a b ne => by rw [neg_vecMul, ← h.2 a b ne]; simp [symm]; abel⟩
  obtain ⟨α, e⟩ := v.root_of_nonneg ne (neg_nonneg.2 p) (neg_ne_zero.2 fun e => by simp [e] at μ0)
  exact ⟨-α, by simp [e, neg_vecMul]⟩

theorem line (h : IsVec G α.wt X) (k : IsVec G α.wt Y) (ne : Y ≠ 0) : ∃ q : ℚ, X = q • Y := by
  obtain ⟨w, i, rfl⟩ := α.exists_simple
  obtain ⟨φ, inj, v⟩ := exists_weyl G w⁻¹
  have key {X} (h : IsVec G (w • C.simple i).wt X) : ∃ q : ℚ, q • intMap ℚ (G.e i) = φ X := by
    have : IsVec G (C.A i) (φ X) := by simpa using v h
    simpa [Submodule.mem_span_singleton] using simple (G := G) (X := φ X) (c := Pi.single i 1) (i := i) (by rwa [single_one_vecMul]) (by simp) (by simp +contextual)
  obtain ⟨⟨p, e⟩, q, f⟩ := And.intro (key h) (key k)
  have : q ≠ 0 := fun z => ne (inj (by simp [← f, z]))
  exact ⟨p / q, inj (by simp [← e, ← f, smul_smul, this])⟩
end IsVec

variable (G α T) in
structure IsTriple : Prop where
  h : T.h = (G.wt · ⬝ᵥ α.co)
  e : IsVec G α.wt (intMap ℚ T.e)
  f : IsVec G (-α.wt) (intMap ℚ T.f)

variable (G) in
theorem isTriple_simple (i) : IsTriple G (C.simple i) (G.simpleTriple i) :=
  ⟨by simp [simpleTriple], ⟨Submodule.mem_sup_left (e_mem G i), (G.homog_e i).map (Int.castRingHom ℚ)⟩,
    Submodule.mem_sup_right (e_mem G.symm i), (G.homog_f i).map (Int.castRingHom ℚ)⟩

theorem IsVec.int {X : Matrix n n ℤ} (h : IsVec G μ (intMap ℚ X)) : Homog G.wt μ X := fun a b ne => h.2 a b (by simpa)

namespace IsTriple
variable (t : IsTriple G α T)
include t

theorem symm : IsTriple G (-α) T.symm := ⟨by ext; simp [Triple.symm, t.h], α.neg_wt ▸ t.f, by rw [α.neg_wt, neg_neg]; exact t.e⟩

theorem conj (i) : ∃ T', IsTriple G (C.s i • α) T' ∧ SemiconjBy (G.N i).1 T.e T'.e ∧ SemiconjBy (G.N i).1 T.f T'.f := by
  let φ := MulSemiringAction.toRingHom _ (Matrix n n ℤ) (ConjAct.toConjAct (G.N i : GL n ℤ))
  have N : Units.map (intMap ℚ).toMonoidHom (G.N i) = G.N i := Units.ext (Triple.coe_w _).symm
  have v {μ X} (h : IsVec G μ (intMap ℚ X)) : IsVec G ((C.s i).wt μ) (intMap ℚ (φ X)) := by
    rw [show φ X = (G.N i).1 * X * (G.N i)⁻¹.1 from rfl, map_mul, map_mul]
    have := h.conj i
    rwa [← N] at this
  have dvd {X} (h : Divided X) (k a b) : (k.factorial : ℤ) ∣ (φ X ^ k) a b := by
    rw [← map_pow, ← h.smul_dpow, map_zsmul]; exact dvd_mul_right _ _
  refine ⟨⟨(G.wt · ⬝ᵥ (C.s i • α).co), φ T.e, φ T.f, fun a b ne => ?_, fun a b ne => ?_, ?_, dvd T.divided, dvd T.divided_f⟩,
    ⟨rfl, v t.e, by simpa using v t.f⟩, Units.mk_semiconjBy _ _, Units.mk_semiconjBy _ _⟩
  · rw [← sub_dotProduct, (v t.e).int a b ne]; simp
  · rw [← sub_dotProduct, (v t.f).int a b ne]; simp
  · rw [← map_mul, ← map_mul, ← map_sub, T.lie, t.h]
    exact (Units.mul_inv_eq_iff_eq_mul (G.N i)).2 (by simpa using (G.moves_N i).mul_diagonal (· ⬝ᵥ (C.s i • α).co))

theorem trace_h : ∃ D, trace (diagonal T.h * D) = 1 := by
  obtain ⟨w, i, rfl⟩ := α.exists_simple
  obtain ⟨m, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (G.span_wt.ge (Submodule.mem_top (x := w.wt (Pi.single i 1))))
  exact ⟨diagonal m, by simpa [t.h, sum_dotProduct, mul_comm] using congr($e ⬝ᵥ w.co (Pi.single i 1))⟩

theorem trace_e : ∃ D, trace (T.e * D) = 1 := by
  obtain ⟨D, e⟩ := t.trace_h
  refine ⟨T.f * D - D * T.f, ?_⟩
  rw [← e, ← T.lie, mul_sub, sub_mul, trace_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle T.e D]

theorem exists_smul (t' : IsTriple G α T') : ∃ k : ℤ, T'.e = k • T.e := by
  obtain ⟨D, e⟩ := t.trace_e
  obtain ⟨q, f⟩ := t'.e.line t.e ((map_ne_zero_iff _ intMap_injective).2 fun z => by simp [z] at e)
  have tr (X : Matrix n n ℤ) : trace (intMap ℚ X * intMap ℚ D) = ((trace (X * D) : ℤ) : ℚ) := by simp [trace, mul_apply]
  have : (trace (T'.e * D) : ℤ) = q := by rw [← tr, f, smul_mul_assoc, trace_smul, tr, e]; simp
  exact ⟨trace (T'.e * D), intMap_injective (R := ℚ) (by rw [f, map_zsmul, ← this, Int.cast_smul_eq_zsmul])⟩

theorem unique (t' : IsTriple G α T') : ∃ ε : ℤˣ, T'.e = ε.1 • T.e ∧ T'.f = ε.1 • T.f := by
  obtain ⟨⟨k, e⟩, l, f : T'.f = l • T.f⟩ := And.intro (t.exists_smul t') (t.symm.exists_smul t'.symm)
  obtain ⟨D, tr⟩ := t.trace_h
  have : (k * l) • diagonal T.h = diagonal T.h := by
    conv_rhs => rw [t.h, ← t'.h, ← T'.lie, e, f]
    rw [← T.lie]; simp only [smul_mul_assoc, mul_smul_comm]; module
  have : k * l = 1 := by simpa only [smul_mul_assoc, trace_smul, tr, smul_eq_mul, mul_one] using congr(trace ($this * D))
  obtain rfl := Int.eq_of_mul_eq_one this
  exact ⟨⟨k, k, this, this⟩, e, f⟩
end IsTriple

variable (G α) in
theorem exists_triple : ∃ T, IsTriple G α T ∧ ∀ i, α = C.simple i → T = G.simpleTriple i := by
  by_cases! h : ∃ i, α = C.simple i
  · obtain ⟨i, rfl⟩ := h
    exact ⟨_, isTriple_simple G i, fun j e => by rw [simple_injective e]⟩
  suffices ∃ T, IsTriple G α T by simpa [h]
  exact α.induction (fun i => ⟨_, isTriple_simple G i⟩) fun i α ⟨T, t⟩ => (t.conj i).imp fun _ => And.left

end Lie
end ArthurParameters.Chevalley
