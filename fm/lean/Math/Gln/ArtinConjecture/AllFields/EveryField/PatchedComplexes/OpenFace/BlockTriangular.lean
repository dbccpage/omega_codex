import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Defs
noncomputable section
open scoped Classical
open Matrix Function Topology Filter
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.Sh.Face
open Ch _root_.ArtinAllFields.Cx Lc
variable {p N M : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {S : Set (Pl K)}

variable (X) in
def fstRho (k : ℕ) (ρ : Representation R (GA K M) W) : Representation R (GA K M) W where
  toFun g := eps p .univ R (X.cls g) ^ k • ρ g
  map_one' := by simp
  map_mul' _ _ := by simp only [map_mul, mul_pow, smul_mul_smul_comm]

theorem fstRho_apply (k) (ρ : Representation R (GA K M) W) (g) : fstRho X k ρ g = eps p .univ R (X.cls g) ^ k • ρ g := rfl

variable (X) in
abbrev fstRep (k : ℕ) (V : Rep.{0} R (GA K M)) : Rep.{0} R (GA K M) := .of (fstRho X k V.ρ)

namespace InductionInStages₄
variable {δ : Fin N → (Af K)ˣ →* Rˣ} {B : Sh.Blk N M K} {b : GA K N} {g : GA K M} {t : Fin N → (Af K)ˣ}

theorem ev_entry (v i j) : ev v ((part S b).val i j) = if v ∈ S then ev v (b.val i j) else if i = j then 1 else 0 :=
  (congrFun₂ (map_part S v b) i j).trans (by by_cases h : v ∈ S <;> simp [h, one_apply])

theorem idx_mono (v) : StrictMono (B.idx v) := fun _ _ h => Nat.add_lt_add_left h _

theorem blk_one : B.IsTri X 1 1 1 :=
  ⟨map_one _, fun v _ i j => by simp only [Units.val_one, one_apply, (idx_mono v).injective.eq_iff], by simp, by simp⟩

theorem blk_part (le : B.V ⊆ S) (h : B.IsTri X b g t) : B.IsTri X (part S b) g fun i => part S (t i) where
  at_ := h.at_
  block v m i j := by rw [ev_entry, if_pos (le m), h.block v m]
  one v i m := by rw [ev_part, h.one v i m, ite_self]
  tri v i j l n := by rw [← part_diag, X.nat_part, ev_entry, ev_entry, h.tri v i j l n]

theorem exists_glue (fin : S.Finite) (g : Pl K → GA K M) : ∃ G : GA K M, ∀ v ∈ S, evG v G = evG v (g v) := by
  induction S, fin using Set.Finite.induction_on with
  | empty => simp
  | @insert u _ _ _ ih =>
    obtain ⟨G, h⟩ := ih
    refine ⟨mix {u} (g u, G), fun v m => ?_⟩
    by_cases e : v = u
    · subst e; simp
    · simp [e, h v (m.resolve_left e)]

variable (X) in
theorem exists_isTri_of_mem_bor (fin : B.V.Finite) (h : b ∈ BorelIwasawa.borel₂ N K) : ∃ g t, B.IsTri X b g t := by
  have u (v) : IsUnit (b.val.submatrix (B.idx v) (B.idx v)) := by
    rw [isUnit_iff_isUnit_det, det_of_upperTriangular (M := b.val.submatrix (B.idx v) (B.idx v)) fun i j l => h (idx_mono v l)]
    exact IsUnit.prod_univ_iff.2 fun i => (BorelIwasawa.dg (B.idx v i) ⟨b, h⟩).isUnit
  obtain ⟨G, hG⟩ := exists_glue fin fun v => (u v).unit
  obtain ⟨t, ht⟩ : ∃ t, X.IsTri b t := ⟨_, BorelIwasawa.isTri_tor X ⟨b, h⟩⟩
  refine ⟨part B.V G, fun i => part {v | ¬ B.Has v i} (t i), by simp [part_part], fun v m i j => ?_, fun v i m => ?_, fun v i j l n => ?_⟩
  · rw [ev_entry, if_pos m]; exact (congrArg (·.val i j) (hG v m)).symm
  · rw [ev_part, if_neg (by simpa)]
  rw [ht i j l, nat_diag, nat_diag, val_diag, val_diag]
  obtain rfl | ne := eq_or_ne i j
  · rw [and_self] at n
    rw [diagonal_apply_eq, diagonal_apply_eq, ← val_evalUnits, ← val_evalUnits]; simp [n]
  · simp [ne]

theorem det_blk {F : Type} [CommRing F] {A : Matrix (Fin N) (Fin N) F} {d : Fin N → F} {v} (one : ∀ i : Fin N, B.Has v i → d i = 1)
    (h : ∀ i j : Fin N, j ≤ i → ¬ (B.Has v i ∧ B.Has v j) → A i j = diagonal d i j) :
    A.det = (A.toSquareBlockProp (B.Has v ·)).det * ∏ i, d i := by
  let A' : Matrix (Fin N) (Fin N) F := .of fun i j => if B.Has v i ∧ B.Has v j then A i j else diagonal d i j
  let β (i : Fin N) : ℕ := if B.Has v i then B.o v else i
  have k {i j} (l : β j < β i) : j < i ∧ ¬ (B.Has v i ∧ B.Has v j) := by
    simp only [β] at l; split_ifs at l <;> grind [Blk.Has]
  have a : A.BlockTriangular β := fun i j l => (h i j (k l).1.le (k l).2).trans (diagonal_apply_ne _ (k l).1.ne')
  have a' : A'.BlockTriangular β := fun i j l => (if_neg (k l).2).trans (diagonal_apply_ne _ (k l).1.ne')
  have e : A'.det = A.det := by
    rw [a.det, a'.det]
    refine Finset.prod_congr rfl fun x _ => congrArg _ (Matrix.ext fun ⟨i, hi⟩ ⟨j, hj⟩ => ite_eq_left_iff.2 fun n => (h i j ?_ n).symm)
    simp only [β] at hi hj n; clear k; split_ifs at hi hj <;> grind [Blk.Has]
  rw [← e, twoBlockTriangular_det A' (B.Has v ·) fun i n j m => (if_neg (n ·.1)).trans (diagonal_apply_ne _ fun e => n (e ▸ m)),
    show A'.toSquareBlockProp (fun i => ¬ B.Has v i) = diagonal (d ·.1) from
      Matrix.ext fun i j => (if_neg (i.2 ·.1)).trans (by simp [diagonal_apply, Subtype.ext_iff]),
    det_diagonal, ← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin N => B.Has v i) d,
    Fintype.prod_eq_one (fun i : {i : Fin N // B.Has v i} => d i) fun i => one i i.2, one_mul]
  exact congrArg (det · * _) (Matrix.ext fun i j => if_pos ⟨i.2, j.2⟩)

theorem blk_cls (h : B.IsTri X b g t) : X.cls b = X.cls g * ∏ i, t i := by
  rw [← det_diag, ← cls_nat X]
  refine idele_ext fun v => ?_
  suffices (evG v b).det = (evG v g).det * (evG v (X.nat (Cx.diag t))).det by
    simp only [map_mul, evalUnits_cls, this]; split_ifs; exacts [mul_inv _ _, rfl]
  ext : 1
  simp only [Units.val_mul, GeneralLinearGroup.val_det_apply, val_evalGL]
  rw [nat_diag, map_diag, det_diagonal]
  refine (det_blk (B := B) (v := v) (fun i m => ?_) fun i j l n => ?_).trans (congrArg (· * _) ?_)
  · have : evU v (t i) = 1 := Units.ext (h.one v i m)
    rw [← val_evalUnits]; simp [this]
  · rw [← map_diag, ← nat_diag]; exact h.tri v i j l n
  by_cases m : v ∈ B.V
  · let e : Fin M ≃ {i : Fin N // B.Has v i} := .ofBijective (fun i => ⟨B.idx v i, m, by simp [Blk.idx]⟩)
      ⟨fun _ _ e => (idx_mono v).injective (congrArg Subtype.val e),
        fun ⟨i, _, _, _⟩ => ⟨⟨i - B.o v, by omega⟩, by ext; simp only [Blk.idx]; omega⟩⟩
    rw [← det_submatrix_equiv_self e]; exact congrArg det (Matrix.ext (h.block v m))
  · have : IsEmpty {i : Fin N // B.Has v i} := ⟨fun i => m i.2.1⟩
    rw [det_isEmpty, ← h.at_, map_part, if_neg m, det_one]

theorem eps_part (T : Set (Pl K)) (x) : eps p T R (part S x) = eps p (T ∩ S) R x := by simp only [eps, MonoidHom.comp_apply, part_part]

theorem eps_prod (fin : S.Finite) (h : part S g = g) (T : Set (Pl K)) :
    eps p T R (X.cls g) = ∏ v ∈ fin.toFinset, eps p {v} R (X.cls g) ^ if v ∈ T then 1 else 0 := by
  conv_lhs => rw [← h, cls_part]
  generalize X.cls g = x
  simp only [eps, MonoidHom.comp_apply, pow_ite, pow_one, pow_zero, ← Finset.prod_filter, ← map_prod]
  congr 2
  exact idele_ext fun v => by by_cases v ∈ T <;> simp [*]

variable (R X B) in
def nu (g : GA K M) : Rˣ := ∏ᶠ v ∈ B.V, eps p {v} R (X.cls g) ^ if v ∈ X.P then B.o v else N - M - B.o v

theorem nu_left {n n'} {B : Sh.Blk (n + n') M K} {B' : Sh.Blk n M K} (hV : B.V = B'.V) (ho : ∀ v ∈ B.V, B.o v = B'.o v) (fin : B.V.Finite)
    (h : part B.V g = g) : nu R X B g = eps p .univ R (X.cls g) ^ n' * nu R X B' g / eps p X.P R (X.cls g) ^ n' := by
  rw [eq_div_iff_mul_eq', eps_prod fin h X.P, eps_prod fin h .univ]
  simp only [nu, ← hV, finprod_mem_eq_finite_toFinset_prod _ fin, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← pow_mul, ← pow_add]
  refine Finset.prod_congr rfl fun v m => congrArg _ ?_
  have := ho v (by simpa using m); have := B'.le v
  rw [if_pos (Set.mem_univ v)]; split_ifs <;> omega

theorem nu_right {n n'} {B : Sh.Blk (n + n') M K} {B' : Sh.Blk n' M K} (hV : B.V = B'.V) (ho : ∀ v ∈ B.V, B.o v = n + B'.o v) (fin : B.V.Finite)
    (h : part B.V g = g) : nu R X B g = eps p X.P R (X.cls g) ^ n * nu R X B' g := by
  rw [eps_prod fin h X.P]
  simp only [nu, ← hV, finprod_mem_eq_finite_toFinset_prod _ fin, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← pow_mul, ← pow_add]
  refine Finset.prod_congr rfl fun v m => congrArg _ ?_
  have := ho v (by simpa using m)
  split_ifs <;> omega

variable (S) in
structure Cuts (π : Submodule R (GA K N → W)) (T : GA K N → Module.End R W → Prop) : Prop where
  one : T 1 1
  mem : ∀ f : GA K N → W, (∀ a, f (part S a) = f a) → (∀ᶠ x in 𝓝 1, ∀ a, f (x * a) = f a) → (f ∈ π ↔ ∀ b A, T b A → ∀ a, A (f (a * b)) = f a)

theorem mul_part {f : GA K N → W} (h : ∀ a, f (part S a) = f a) (a b) : f (a * part S b) = f (a * b) := by
  rw [← h, ← h (a * b)]; simp [part_part]

theorem cuts_flagged_isTri : Cuts S (X.principalSeriesAt W S δ) fun b A => ∃ t, X.IsTri b t ∧ A = (X.wt S δ t)⁻¹ • 1 := by
  refine ⟨⟨1, by simp [Side.IsTri], by simp⟩, fun f h _ => ⟨?_, fun k b t i a => ?_⟩⟩
  · rintro k b _ ⟨t, i, rfl⟩ a
    rw [← mul_part h]; exact (inv_smul_eq_iff (g := X.wt S δ t)).2 (k b t i a)
  · rw [mul_part h]; exact (inv_smul_eq_iff (g := X.wt S δ t)).1 (k b _ ⟨t, i, rfl⟩ a)

theorem cuts_par (fin : S.Finite) (le : B.V ⊆ S) (V : Rep.{0} R (GA K M)) :
    Cuts S (indSub (parRel X S δ B) V) fun b A => ∃ g t, B.IsTri X b g t ∧ A = ((X.wt S δ t)⁻¹ * nu R X B g) • V.ρ g := by
  have mem {b g t} (i : B.IsTri X b g t) : (b, g, ((X.wt S δ t)⁻¹ * nu R X B g).val) ∈ parRel X S δ B :=
    ⟨_, blk_part le i, by rw [BorelIwasawa.wt_part]; rfl⟩
  refine ⟨⟨1, 1, blk_one, by simp [nu]⟩, fun f h sm => ⟨?_, fun k => ⟨?_, sm, _, isCompact_cong (p := 1), fun a n => ?_⟩⟩⟩
  · rintro k b _ ⟨g, t, i, rfl⟩
    exact k.1 _ (mem i)
  · rintro b ⟨t, i, e⟩ a
    rw [e, ← mul_part h]; exact k _ _ ⟨_, t, i, rfl⟩ a
  obtain ⟨b, m, c⟩ := BorelIwasawa.iwasawa a
  obtain ⟨g, t, i⟩ := exists_isTri_of_mem_bor X (fin.subset le) m
  exact (n _ (mem i) c).elim

end ArtinAllFields.EF.Sh.Face.InductionInStages₄
