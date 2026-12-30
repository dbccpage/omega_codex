import Gln.ArtinConjecture.AllFields.Chains.Homotopy
noncomputable section
open scoped Classical
open Function Filter
namespace ArtinAllFields.Zeta.Tate
open Ch
variable {Λ R M N L : Type} [CommRing Λ] [CommRing R] [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] [AddCommGroup L] [Module Λ L]

variable (Λ) in
structure Per where
  s : Λ
  w : Λ
  zero : w * s * s = 0

def sg (k : ℤ) : ℤ := if Even k then 1 else -1

theorem sg_sub_one_eq_neg (k) : sg (k - 1) = -sg k := by grind [sg]

@[simp] theorem sg_smul_sg_smul (k) (x : M) : sg k • sg k • x = x := by unfold sg; split_ifs <;> simp

namespace Per
variable (P : Per Λ)

def c (k : ℤ) : Λ := if Even k then P.s else P.w * P.s

theorem c_c (k) (x : M) : P.c k • P.c (k - 1) • x = 0 := by
  simp only [c, Int.even_sub_one, smul_smul]
  split_ifs <;> simp [P.zero, mul_comm P.s]

def D (δ : M →+ M) : (ℤ → M) →+ ℤ → M := .mk' (fun x k => sg k • δ (x k) + P.c (k - 1) • x (k - 1)) fun _ _ => by ext; simp; abel

theorem D_apply (δ : M →+ M) (x k) : P.D δ x k = sg k • δ (x k) + P.c (k - 1) • x (k - 1) := rfl

theorem up (δ : M →+ M) (lin : ∀ (r : Λ) x, δ (r • x) = r • δ x) (K : Submodule Λ M) (ex : ∀ z ∈ K, δ z = 0 → ∃ w ∈ K, δ w = z) {x : ℤ → M} {n}
    (m : ∀ k, x k ∈ K) (z : ∀ k ≤ n, x k = 0) (cy : ∀ k, P.D δ x k = 0) : ∃ w : ℤ → M, (∀ k ≤ n, w k = 0) ∧ ∀ k, w k ∈ K ∧ P.D δ w k = x k := by
  choose! h hK hd using ex
  obtain ⟨w, lo, hi⟩ : ∃ w : ℤ → M, (∀ k ≤ n, w k = 0) ∧ ∀ k > n, w k = sg k • h (x k - P.c (k - 1) • w (k - 1)) := by
    refine ⟨fun k => (k - n).toNat.rec 0 fun j y => sg (n + j + 1) • h (x (n + j + 1) - P.c (n + j + 1 - 1) • y), fun k l => ?_, fun k l => ?_⟩
    · simp [show (k - n).toNat = 0 by omega]
    · simp only [show (k - n).toNat = (k - 1 - n).toNat + 1 by omega, show n + (k - 1 - n).toNat + 1 = k by omega]
  refine ⟨w, lo, Int.strongRec (m := n + 1) (fun k l => by simp [D_apply, lo k (by omega), lo (k - 1) (by omega), z k (by omega)]) fun k l ih => ?_⟩
  obtain ⟨a, b⟩ := ih (k - 1) (by omega)
  have mem := sub_mem (m k) (K.smul_mem (P.c (k - 1)) a)
  have c : δ (x k - P.c (k - 1) • w (k - 1)) = 0 := by
    simpa [D_apply, ← b, c_c, sg_sub_one_eq_neg, smul_comm (P.c _) (sg k), lin, ← sub_eq_add_neg, smul_sub] using congr(sg k • $(cy k))
  rw [D_apply, hi k l, map_zsmul, sg_smul_sg_smul, hd _ mem c]
  exact ⟨zsmul_mem (hK _ mem c) _, sub_add_cancel ..⟩

variable (M) in
def Free : Prop := ∀ k (x : M), P.c k • x = 0 → ∃ y, P.c (k - 1) • y = x

variable (M) in
@[nolint unusedArguments] def T (_ : Per Λ) : Submodule Λ (ℤ → M) where
  carrier := {x | ∃ n, ∀ k ≤ n, x k = 0}
  zero_mem' := by simp
  add_mem' := fun ⟨m, a⟩ ⟨n, b⟩ => ⟨min m n, by simp +contextual [a, b]⟩
  smul_mem' := fun _ _ ⟨n, a⟩ => ⟨n, by simp +contextual [a]⟩

variable {P} in
def op (x : P.T M) (j : ℤ) (f : ℤ → N) (h : ∀ k, x.1 (k + j) = 0 → f k = 0) : P.T N :=
  ⟨f, x.2.elim fun n z => ⟨n - j, fun k l => h k (z _ (by omega))⟩⟩

@[simp] theorem op_val (x : P.T M) (j) (f : ℤ → N) (h) : (op x j f h).1 = f := rfl

def map (f : M →ₗ[Λ] N) : P.T M →ₗ[Λ] P.T N := (f.compLeft ℤ).restrict fun _ ⟨n, a⟩ => ⟨n, by simp +contextual [a]⟩

@[simp] theorem map_val (f : M →ₗ[Λ] N) (x k) : (P.map f x).1 k = f (x.1 k) := rfl

theorem mem_range {f : M →ₗ[Λ] N} (y : P.T N) (h : ∀ k, ∃ x, f x = y.1 k) : ∃ x, P.map f x = y := by
  choose x h using h
  exact ⟨op y 0 (fun k => if y.1 k = 0 then 0 else x k) (by simp +contextual), by ext k; by_cases z : y.1 k = 0 <;> simp [z, h]⟩

variable [DifferentialGrading M] [DifferentialGrading N] [DifferentialGrading L] {e : ℤ} {f : M →ₗ[Λ] N}

instance : DifferentialGrading (P.T M) where
  d := .mk' (fun x => ⟨P.D d x, x.2.imp fun n z k l => by simp [D_apply, z k l, z (k - 1) (by omega)]⟩) fun _ _ => Subtype.ext (map_add (P.D d) _ _)
  X _ := ⊤

theorem d_val (x : P.T M) (k) : (d x).1 k = sg k • d (x.1 k) + P.c (k - 1) • x.1 (k - 1) := rfl

theorem cycle_iff {x : P.T M} : d x = 0 ↔ ∀ k, sg k • d (x.1 k) + P.c (k - 1) • x.1 (k - 1) = 0 := Subtype.ext_iff.trans funext_iff

theorem dd (h : IsDifferentialGraded Λ M) (x : P.T M) : d (d x) = 0 := P.cycle_iff.2 fun k => by simp [d_val, h.d_smul, h.dd, c_c, sg_sub_one_eq_neg, smul_comm (P.c _) (sg k)]

theorem hom (h : ∀ x, d (f x) = f (d x)) : IsHom 0 (P.map f) := ⟨fun _ _ _ => trivial, fun x => by ext; simp [d_val, h]⟩

theorem isSES_map {p : N →ₗ[Λ] L} (s : IsSES f p) (h : IsDifferentialGraded Λ N) : IsSES (P.map f) (P.map p) where
  left := (P.hom s.left).comm
  right := (P.hom s.right).comm
  inj _ _ e := by ext k; exact s.inj congr($(e).1 k)
  surj y := P.mem_range y fun _ => s.surj _
  exact y := ⟨fun e => P.mem_range y fun k => (s.exact _).1 congr($(e).1 k), fun ⟨x, e⟩ => by ext k; exact (s.exact _).2 ⟨x.1 k, congr($(e).1 k)⟩⟩
  dd := P.dd h

theorem qis (q : IsQuasiIsomorphism f) (h : IsHom e f) (hM : IsDifferentialGraded Λ M) (hN : IsDifferentialGraded Λ N) : IsQuasiIsomorphism (P.map f) := by
  rw [IsQuasiIsomorphism.iff_cone h] at q
  rw [IsQuasiIsomorphism.iff_cone (P.hom h.comm)]
  let J (z : P.T M × P.T N) (k) : M × N := (z.1.1 k, sg k • z.2.1 k)
  have hJ (z k) : P.D (IsQuasiIsomorphism.cone f) (J z) k = J (IsQuasiIsomorphism.cone (P.map f) z) k := by
    simp [J, D_apply, IsQuasiIsomorphism.cone, d_val, smul_sub, sg_sub_one_eq_neg, smul_comm (P.c _) (sg k)]
    abel
  intro z cy
  obtain ⟨m, a⟩ := z.1.2
  obtain ⟨n, b⟩ := z.2.2
  obtain ⟨w, lo, h⟩ := P.up (IsQuasiIsomorphism.cone f) (by simp [IsQuasiIsomorphism.cone, hM.d_smul, hN.d_smul, smul_sub]) ⊤ (fun z _ c => (q z c).imp fun _ h => ⟨trivial, h⟩)
    (x := J z) (n := min m n) (fun _ => trivial) (by simp +contextual [J, a, b]) fun k => by rw [hJ, cy]; simp [J]
  obtain ⟨w, rfl⟩ : ∃ u, J u = w := ⟨(⟨fun k => (w k).1, min m n, fun k l => by simp [lo k l]⟩, ⟨fun k => sg k • (w k).2, min m n, fun k l => by simp [lo k l]⟩), by simp [J]⟩
  simp only [hJ] at h
  refine ⟨w, ?_⟩
  ext k
  · exact congr($((h k).2).1)
  · simpa [J] using congr(sg k • $((h k).2).2)

variable {P} (hM : IsDifferentialGraded Λ M)

def pt (i : ℤ) (x : P.T M) : P.T M := op x 0 (fun k => hM.part (i + k) (x.1 k)) (by simp +contextual)

theorem d_pt (i) (x : P.T M) : d (pt hM i x) = pt hM (i - 1) (d x) := by
  ext k
  simp [pt, d_val, hM.d_part, show i + k - 1 = i - 1 + k by ring, show i + (k - 1) = i - 1 + k by ring]

theorem pt_cycle (i) {x : P.T M} (c : d x = 0) : d (pt hM i x) = 0 := by rw [d_pt, c]; ext; simp [pt]

variable (fr : P.Free M)
include hM fr

theorem Free.homog {k i} {x : M} (m : x ∈ DifferentialGrading.X i) (z : P.c k • x = 0) : ∃ y ∈ DifferentialGrading.X i, P.c (k - 1) • y = x :=
  (fr k x z).elim fun y e => ⟨_, hM.part_mem i y, by rw [← map_smul, e, hM.part_self m]⟩

theorem Free.down (i : ℤ) : ∀ n (x : ℤ → M), x n ∈ DifferentialGrading.X i → (∀ k > n, P.D d x k = 0) → ∃ y : P.T M, d y = 0 ∧ ∀ k ≥ n, y.1 k = x k := by
  induction i using Int.strongRec (m := 0) with
  | lt i l =>
    intro n x m c
    have z : x n = 0 := (hM.neg i l).le m
    obtain ⟨y, a, b⟩ : ∃ y : ℤ → M, (∀ k ≤ n, y k = 0) ∧ ∀ k ≥ n, y k = x k := ⟨fun k => x (max k n), by simp +contextual [z]⟩
    refine ⟨⟨y, n, a⟩, P.cycle_iff.2 fun k => ?_, b⟩
    rcases le_or_gt k n with l | l
    · simp [a k l, a (k - 1) (by omega)]
    · simpa only [D_apply, b k l.le, b (k - 1) (by omega)] using c k l
  | ge i _ ih =>
    intro n x m c
    obtain ⟨u, mu, e⟩ := fr.homog hM (k := n) (hM.d_mem m) (by simpa [D_apply, hM.dd, hM.d_smul] using congrArg d (c (n + 1) (by omega)))
    refine (ih (i - 1) (by omega) (n - 1) (update x (n - 1) (-sg n • u)) (by rw [update_self]; exact zsmul_mem mu _) fun k l => ?_).imp
      fun y h => ⟨h.1, fun k l => by rw [h.2 k (by omega), update_of_ne (by omega)]⟩
    rw [D_apply, update_of_ne l.ne']
    rcases eq_or_ne k n with rfl | ne
    · simp [← e, smul_comm (P.c _) (sg k)]
    · rw [update_of_ne (by omega)]
      exact c k (by omega)

theorem Free.finite (i n : ℤ) : ∀ x : P.T M, (∀ k, x.1 k ∈ DifferentialGrading.X (i + k)) → (∀ k > n, x.1 k = 0) → d x = 0 → ∃ y, d y = x := by
  induction n using Int.strongRec (m := -i) with
  | lt n l =>
    refine fun x m z _ => ⟨0, (map_zero d).trans (Subtype.ext (funext fun k => ?_))⟩
    exact ((lt_or_ge n k).elim (z k) fun _ => (hM.neg (i + k) (by omega)).le (m k)).symm
  | ge n _ ih =>
    intro x m z c
    obtain ⟨u, mu, e⟩ := fr.homog hM (k := n) (m n) (by simpa [z] using P.cycle_iff.1 c (n + 1))
    let w : P.T M := pt hM (i + 1) ⟨Pi.single (n - 1) u, n - 2, fun k l => Pi.single_eq_of_ne (by omega) _⟩
    obtain ⟨y, h⟩ := ih (n - 1) (by omega) (x - d w) (fun k => sub_mem (m k) (by rw [d_pt, add_sub_cancel_right]; exact hM.part_mem ..)) (fun k l => by
      rcases eq_or_ne k n with rfl | ne
      · simp [d_val, w, pt, l.ne', hM.part_self mu, e]
      · simp [d_val, w, pt, l.ne', ne, z k (by omega)]) (by rw [map_sub, c, P.dd hM, sub_zero])
    exact ⟨y + w, by rw [map_add, h, sub_add_cancel]⟩

theorem Free.retract {i : N →ₗ[Λ] M} (hi : IsHom 0 i) (hf : IsHom 0 f) (fi : ∀ x, f (i x) = x) (h : M →ₗ[Λ] M)
    (low : ∀ x, x - i (f x) - (d (h x) + h (d x)) ∈ DifferentialGrading.X 0) : IsQuasiIsomorphism (P.map i) := by
  have F := (P.hom hf.comm).comm
  refine ⟨fun x y _ e => ⟨P.map f y, by rw [F, e]; ext; exact fi _⟩, fun x c => ?_⟩
  let H : P.T M := op x 0 (fun k => sg k • h (x.1 k)) (by simp +contextual)
  suffices ∃ w, d w = x - P.map i (P.map f x) - d H from
    this.elim fun w e => ⟨P.map f x, -(w + H), by rw [F, c, map_zero], by rw [map_neg, map_add, e]; abel⟩
  have cy : d (x - P.map i (P.map f x) - d H) = 0 := by simp [F, (P.hom hi.comm).comm, c, P.dd hM]
  have m (k) : (x - P.map i (P.map f x) - d H).1 k ∈ DifferentialGrading.X 0 := by
    have := congr(sg k • $(eq_neg_of_add_eq_zero_left (P.cycle_iff.1 c k)))
    rw [sg_smul_sg_smul] at this
    simpa [H, d_val, this, sg_sub_one_eq_neg, smul_comm (P.c _) (sg k)] using low (x.1 k)
  generalize x - P.map i (P.map f x) - d H = y at cy m
  have z {x : M} (m : x ∈ DifferentialGrading.X 0) : d x = 0 := (hM.neg _ (by omega)).le (hM.d_mem m)
  choose w mw e using fun k => fr.homog hM (k := k) (m k) (by simpa [z (m _)] using P.cycle_iff.1 cy (k + 1))
  refine ⟨op y 1 (fun k => if y.1 (k + 1) = 0 then 0 else w (k + 1)) (by simp +contextual), ?_⟩
  ext k
  simp +contextual [d_val, apply_ite d, z (mw _), e]

theorem Free.periodic {a : Λ →+* R} (su : Surjective a) (as : a P.s = 0) (ε : M →ₛₗ[a] R) (εd : ∀ x, ε (d x) = 0)
    (ε0 : ∀ n ≠ 0, ∀ x ∈ DifferentialGrading.X n, ε x = 0) (ex : ∀ x, ε x = 0 → d x = 0 → ∃ y, d y = x) {f : M →ₗ[Λ] M} {g : ℤ} (hf : IsHom (-g) f) (ev : Even g)
    (one : ∃ z u, d z = P.s • u ∧ ε (f z) = 1) : IsQuasiIsomorphism (P.map f) := by
  have εp : ∀ x, ε (hM.part 0 x) = ε x := hM.induct (fun n x m => by rw [hM.part_apply 0 m]; split_ifs with h; rfl; simp [ε0 n h x m]) (by simp +contextual)
  have εf (x) : ε (f (hM.part g x)) = ε (f x) := by rw [hf.deg.map_part hM hM, add_neg_cancel, εp]
  obtain ⟨z, mz, u, dz, fz⟩ : ∃ z ∈ DifferentialGrading.X g, ∃ u, d z = P.s • u ∧ ε (f z) = 1 :=
    let ⟨z, u, h, k⟩ := one; ⟨_, hM.part_mem g z, _, by rw [hM.d_part, h, map_smul], by rw [εf, k]⟩
  have db : d (f z) = 0 := (hM.neg _ (by omega)).le (hM.d_mem (hf.deg mz))
  have ac (k) : a (P.c k) = 0 := by unfold c; split_ifs <;> simp [as]
  have εD (x : P.T M) (k) : ε ((d x).1 k) = 0 := by simp [d_val, εd, ac]
  have up {x n} := P.up (x := x) (n := n) d hM.d_smul (LinearMap.ker ε) fun x m c => by
    obtain ⟨y, rfl⟩ := ex x m c
    obtain ⟨r, e⟩ := su (ε y)
    exact ⟨y - r • f z, by simp [e, fz], by simp [hM.d_smul, db]⟩
  have inj (x : P.T M) (c : d x = 0) (m : ∀ k, ε (x.1 k) = 0) : ∃ w, d w = x ∧ ∀ k, ε (w.1 k) = 0 :=
    let ⟨n, z⟩ := x.2
    let ⟨w, lo, h⟩ := up m z (P.cycle_iff.1 c)
    ⟨⟨w, n, lo⟩, Subtype.ext (funext fun k => (h k).2), fun k => (h k).1⟩
  have surj (r : ℤ → R) (n) : ∃ x : P.T M, d x = 0 ∧ ∀ k, ε (x.1 k) = if k ≤ n then 0 else r k := by
    obtain ⟨r, rfl⟩ := su.comp_left r
    let x : P.T M := ⟨fun k => if k ≤ n then 0 else r k • f z, n, fun _ l => if_pos l⟩
    obtain ⟨w, e, m⟩ := inj (d x) (P.dd hM x) (εD x)
    exact ⟨x - w, by rw [map_sub, e, sub_self], by simp [m, x, apply_ite ε, fz]⟩
  have F := (P.hom hf.comm).comm
  have zero (k) (x : P.T M) (c : d x = 0) (m : ε (x.1 k) = 0) : ε (f (x.1 (k + g))) = 0 := by
    obtain ⟨w, e, -⟩ := inj _ (pt_cycle hM (-k) c) fun j => by
      rcases eq_or_ne j k with rfl | ne
      · simp [pt, εp, m]
      · exact ε0 (-k + j) (by omega) _ (hM.part_mem ..)
    simpa [F, e, pt, εf] using εD (P.map f w) (k + g)
  have ext (n) (o : ¬ Even n) : ∃ x : P.T M, d x = 0 ∧ x.1 n = z := by
    obtain ⟨w, lo, h⟩ := @up (fun k => P.c (k - 1) • (Pi.single n z : ℤ → M) (k - 1)) n (by simp [ac])
      (fun k l => by simp [show k - 1 ≠ n by omega]) fun k => by
        rw [D_apply, c_c]
        rcases eq_or_ne (k - 1) n with e | ne
        · rw [e, c, if_neg o]; simp [hM.d_smul, dz, smul_smul, P.zero]
        · simp [ne]
    refine (fr.down hM g n (Pi.single n z - w) (by simpa [lo]) fun k l => ?_).imp fun x h => ⟨h.1, by simp [h.2, lo]⟩
    rw [map_sub, Pi.sub_apply, (h k).2]
    simp [D_apply, l.ne']
  have key (k) : ∃ u : Rˣ, ∀ x : P.T M, d x = 0 → ε (f (x.1 (k + g))) = u * ε (x.1 k) := by
    wlog o : ¬ Even k generalizing k
    · refine (this (k - 1) (by grind)).imp fun u h x cy => ?_
      have := h (op x 1 (fun j => (if Even j then -P.w else 1) • x.1 (j + 1)) (by simp +contextual)) (P.cycle_iff.2 fun j => by
        have := P.cycle_iff.1 cy (j + 1)
        simp only [op_val, hM.d_smul, add_sub_cancel_right, sub_add_cancel, sg, c, Int.even_add_one, Int.even_sub_one] at this ⊢
        split_ifs at this ⊢
        · linear_combination (norm := module) P.w • this
        · linear_combination (norm := module) -this)
      simpa only [op_val, if_neg (show ¬ Even (k - 1) by grind), if_neg (show ¬ Even (k - 1 + g) by grind), one_smul, sub_add_cancel,
        show k - 1 + g + 1 = k + g by ring] using this
    obtain ⟨b, cb, eb⟩ := surj 1 (k - 1)
    have h (x : P.T M) (c : d x = 0) : ε (f (x.1 (k + g))) = ε (f (b.1 (k + g))) * ε (x.1 k) := by
      obtain ⟨r, e⟩ := su (ε (x.1 k))
      have := zero k (x - P.map (r • .id) b) (by rw [map_sub, (P.hom (f := r • .id) (hM.d_smul r)).comm, c, cb]; simp) (by simp [e, eb])
      simpa [sub_eq_zero, e, mul_comm] using this
    obtain ⟨x, c, e⟩ := ext (k + g) (by grind)
    exact ⟨.mkOfMulEqOne _ _ ((h x c).symm.trans (by rw [e, fz])), h⟩
  choose v key using key
  refine ⟨fun x y c e => (inj x c fun k => ?_).imp fun _ h => h.1, fun y c => ?_⟩
  · simpa [e, key k x c] using εD y (k + g)
  obtain ⟨n, lo⟩ := y.2
  obtain ⟨x, cx, e⟩ := surj (fun k => (v k)⁻¹ * ε (y.1 (k + g))) (n - g)
  obtain ⟨w, h, -⟩ := inj (P.map f x - y) (by simp [F, c, cx]) fun k => by
    obtain ⟨k, rfl⟩ := add_right_surjective g k
    by_cases l : k + g ≤ n <;> simp [key k x cx, e, le_sub_iff_add_le, l, lo]
  exact ⟨x, w, cx, by rw [h]; abel⟩

end ArtinAllFields.Zeta.Tate.Per
