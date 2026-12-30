import Gln.GaussianModel.Cohomology.Variety.Smooth
import Gln.GaussianModel.Ramanujan.Cycles.Jacobian.Main
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.HilbertPolynomial

noncomputable section
namespace RamanujanBound.Variety
open Jacobian Module Filter CategoryTheory Function

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {x y : X.Point} {l : X.Mod → ℝ}

def Point.degree (y : X.Point) : ℕ := y.sheaf.h 0 0

theorem Mod.onUniv (V : X.Mod) [Module.Finite X.A V] : V.IsCoherentSupportedIn .univ := .of_finite (Set.subset_univ _)

theorem Point.H_sheaf (m : IsMax y) (i : ℕ) (g : X.G) : (y.sheaf.H (i + 1)).deg g = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun c _ => Mod.H_eq_zero_of_dim (M := y.sheaf)
    (fun z h => by rw [m.eq_of_ge (y.over.on.supp h), Point.dim_eq_zero.2 m]; omega) c

theorem Point.euler_sheaf (m : IsMax y) : y.sheaf.euler 0 = y.degree := Mod.euler_eq_h fun _ => y.H_sheaf m _ _

theorem Point.h_sheaf (m : IsMax y) (g : X.G) : y.sheaf.h 0 g = y.degree := Int.ofNat_inj.1 <| by
  rw [← y.euler_sheaf m, ← Mod.euler_eq_h fun _ => y.H_sheaf m _ _]
  simpa using twist_point additive_euler m g

omit [X.Projective] in
theorem Point.smul_sheaf_eq_zero {a : X.A} {v : x.sheaf} (n : v ≠ 0) : a • v = 0 ↔ a ∈ x.ideal := by
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rw [Ne, Submodule.Quotient.mk_eq_zero] at n
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact x.isPrime.mul_mem_iff_mem_or_mem.trans (or_iff_left n)

theorem Point.finrank_sheaf_le (m : IsMax y) (g : X.G) : finrank k (y.sheaf.deg g) ≤ y.degree := by
  have := y.over.on.coherent.finite_H 0 g
  refine (LinearMap.finrank_le_finrank_of_injective (f := y.sheaf.toH.part g) ((injective_iff_map_eq_zero _).2 fun v z => ?_)).trans (y.h_sheaf m g).le
  refine Subtype.ext (by_contra fun n => y.relevant fun a i => ?_)
  obtain ⟨r, e⟩ := toH_eq_zero.1 (congrArg Subtype.val z) a i
  exact y.isPrime.mem_of_pow_mem r ((Point.smul_sheaf_eq_zero n).1 e)

theorem Point.degree_pos (m : IsMax y) : 0 < y.degree :=
  (finrank_pos_iff_exists_ne_zero (R := k) (M := y.sheaf.deg 0) |>.2 ⟨⟨_, 1, X.one_mem, rfl⟩,
    fun z => y.ideal.one_notMem ((Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val z))⟩).trans_le (y.finrank_sheaf_le m 0)

theorem isAdditive_euler_real (S : Set X.Point) : IsAdditive S fun V : X.Mod => (V.euler 0 : ℝ) := additive_euler.map (Int.castAddHom ℝ)

theorem IsAdditive.exists_colength (hl : IsAdditive .univ l) (lt : x < y) (my : IsMax y) (m : ℕ) :
    ∃ (N : X.Mod) (i : N ⟶ x.sheaf), Injective i ∧ Nontrivial N ∧ l N + m * l y.sheaf = l x.sheaf ∧
      ∀ g, finrank k (x.sheaf.deg g) ≤ finrank k (N.deg g) + m * y.degree := by
  induction m with
  | zero => exact ⟨_, 𝟙 _, injective_id, Submodule.Quotient.nontrivial_iff.2 x.isPrime.ne_top, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨N, i, inj, _, e, r⟩ := ih
    have := (x.over.of_injective i inj).finite
    obtain ⟨v, n⟩ := exists_ne (0 : N)
    have tf {a : X.A} (z : a • v = 0) : a ∈ x.ideal := (Point.smul_sheaf_eq_zero ((map_ne_zero_iff i.hom inj).2 n)).1 (by rw [← map_smul, z, map_zero])
    obtain ⟨g, u, hu, w, nz⟩ : ∃ g, ∃ u ∈ (N.ihom y.sheaf).deg g, ∃ w, u w ≠ 0 := by
      by_contra! c
      obtain ⟨a, m, reg⟩ := (IsSMulRegular.subsingleton_linearMap_iff (R := X.A) (N := N) (M := y.sheaf)).1 <| subsingleton_of_forall_eq 0 <|
        (N.ihom y.sheaf).induction (fun g u h => LinearMap.ext (c g u h)) (by simp +contextual)
      have : Nontrivial y.sheaf := Submodule.Quotient.nontrivial_iff.2 y.isPrime.ne_top
      obtain ⟨w, n⟩ := exists_ne (0 : y.sheaf)
      exact n (reg.right_eq_zero_of_smul (y.over.kills a (lt.le (tf (mem_annihilator.1 m v))) w))
    let U : N ⟶ y.sheaf.twist g := ⟨u, hu _ _⟩
    obtain ⟨t, ty, tx⟩ := SetLike.exists_of_lt (show x.ideal < y.ideal from lt)
    refine ⟨Mod.ker U, N.incl _ ≫ i, inj.comp Subtype.val_injective,
      ⟨⟨t • v, (u.map_smul t v).trans (y.over.kills t ty _)⟩, 0, fun z => tx (tf (congrArg Subtype.val z))⟩, ?_, fun d => ?_⟩
    · have a := hl.ker_sub_coker N.onUniv (Mod.onUniv _) U
      rw [twist_point (hl.mono (Set.subset_univ _)) my, hl.null (V := Mod.coker U)] at a
      · push_cast; linarith
      obtain ⟨b, q⟩ := Submodule.Quotient.mk_surjective _ (u w)
      refine Mod.IsCoherentSupportedIn.null (.of_finite fun z s => nz (q ▸ (Submodule.Quotient.mk_eq_zero _).2 ?_))
      obtain rfl := my.eq_of_ge (((y.over.on.twist g).quot _).supp s)
      refine annihilator_le_of_mem_support s (mem_annihilator.2 ?_)
      rintro ⟨⟨c⟩⟩
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨c • w, (u.map_smul c w).trans (q ▸ congrArg Submodule.Quotient.mk (mul_comm c b))⟩
    · have a := Mod.finrank_le (d := d) (N.incl U.hom.ker) U (LinearMap.exact_subtype_ker_map _) ((Mod.ker U).finite_deg d) inferInstance
      have b : finrank k ((y.sheaf.twist g).deg d) ≤ _ := y.finrank_sheaf_le my _
      linarith [r d]

theorem IsAdditive.twist_curve (hl : IsAdditive .univ l) (d : x.dim = 1) {s : X.Form} (hs : s.val ∉ x.ideal) (n : ℕ) :
    l (x.sheaf.twist (n • s.deg)) = l x.sheaf + n * l (divisor x s) := by
  have p : (s ^ n).val ∉ x.ideal := fun m => hs (x.isPrime.mem_of_pow_mem n m)
  have := divisor_eq ((hl.twist (n • s.deg)).mono (Set.subset_univ _)) p
  rw [twist_finite hl (Mod.onUniv _) fun _ m => isMax_of_mem d p ((on_quot subset_rfl).supp m), divisor_nsmul (hl.mono (Set.subset_univ _)) d hs p rfl,
    hl.twist_twist (Mod.onUniv _), Form.deg_pow, add_neg_cancel, hl.twist_zero (Mod.onUniv _), nsmul_eq_mul] at this
  linarith

theorem IsAdditive.slope_le (hl : IsAdditive .univ l) (pos : ∀ y : X.Point, IsMax y → 0 ≤ l y.sheaf) (d : x.dim = 1) (lt : x < y) (my : IsMax y) {s : X.Form}
    (hh : X.Polarises s.deg) (hs : s.val ∉ x.ideal) : (divisor x s).euler 0 * l y.sheaf ≤ y.degree * l (divisor x s) := by
  have nonneg (V : X.Mod) {b : X.Form} (n : b.val ∉ x.ideal) (o : V.IsCoherentSupportedIn (X.zeros (.span {b.val} ⊔ x.ideal))) : 0 ≤ l V :=
    o.induction (fun _ n => (hl.null n).ge) (fun z m g => have m := isMax_of_mem d n (o.supp m); (pos z m).trans (twist_point (hl.mono (Set.subset_univ _)) m g).ge)
      fun _ _ _ o e a b => (add_nonneg a b).trans (hl.ext (o.mono (Set.subset_univ _)) e).ge
  have key {m n : ℕ} (big : m * y.degree < finrank k (x.sheaf.deg (n • s.deg))) : m * l y.sheaf ≤ n * l (divisor x s) := by
    obtain ⟨N, i, inj, -, e, r⟩ := hl.exists_colength lt my m
    have := (x.over.of_injective i inj).finite
    obtain ⟨v, z⟩ := (finrank_pos_iff_exists_ne_zero (R := k) (M := N.deg (n • s.deg))).1 (by linarith [r (n • s.deg)])
    obtain ⟨b, hb, q : Submodule.Quotient.mk b = _⟩ := i.map_mem v.2
    have bx : b ∉ x.ideal := fun m => z (Subtype.ext ((map_eq_zero_iff i.hom inj).1 (q ▸ (Submodule.Quotient.mk_eq_zero _).2 m)))
    let B : X.Form := ⟨_, b, hb⟩
    let p := X.O.toQuot x.ideal ≫ x.sheaf.toQuot i.hom.range
    have le : .span {B.val} ⊔ x.ideal ≤ p.hom.ker := sup_le ((Ideal.span_singleton_le_iff_mem _).2 ((Submodule.Quotient.mk_eq_zero _).2 ⟨v, q.symm⟩))
      fun a m => congrArg i.hom.range.mkQ ((Submodule.Quotient.mk_eq_zero _).2 m)
    let u : divisor x B ⟶ Mod.coker i := ⟨Submodule.liftQ _ p.hom le, by rintro _ _ ⟨a, h, rfl⟩; exact p.map_mem h⟩
    have a := hl.ext (Mod.onUniv _) ⟨(divisor x B).incl u.hom.ker, u, Subtype.val_injective, LinearMap.exact_subtype_ker_map _, by rintro ⟨⟨a⟩⟩; exact ⟨Submodule.Quotient.mk a, rfl⟩⟩
    have c := hl.ext (Mod.onUniv _) ⟨i, x.sheaf.toQuot i.hom.range, inj, LinearMap.exact_map_mkQ_range _, Submodule.mkQ_surjective _⟩
    rw [divisor_nsmul (t := B) (hl.mono (Set.subset_univ _)) d hs bx rfl, nsmul_eq_mul] at a
    have i' : X.Homog (.span {B.val} ⊔ x.ideal) := ⟨(X.homog_span fun _ h => ⟨_, h ▸ B.mem⟩).out.sup x.homog.out⟩
    have o : (divisor x B).IsCoherentSupportedIn _ := @on_quot _ _ X _ _ i' subset_rfl
    linarith [nonneg (b := B) (Mod.ker u) bx (o.sub u.hom.ker)]
  have H := nonneg _ hs (on_quot subset_rfl)
  have e : (0 : ℝ) < y.degree := mod_cast y.degree_pos my
  by_contra! c
  obtain ⟨n, good, big⟩ := ((hh.eventually_good x.sheaf 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 c)).eventually_gt_atTop
    ((y.degree - x.sheaf.euler 0) * l y.sheaf))).exists
  have q := (isAdditive_euler_real _).twist_curve d hs n
  rw [Mod.euler_twist, good.euler, zero_add, Int.cast_natCast] at q
  replace key := @key (n := n)
  generalize finrank k (x.sheaf.deg (n • s.deg)) = r at q key
  obtain ⟨m, a, b⟩ : ∃ m : ℕ, m * l y.sheaf ≤ n * l (divisor x s) ∧ r ≤ m * y.degree + y.degree := by
    cases r with
    | zero => exact ⟨0, by simpa using mul_nonneg n.cast_nonneg H, by simp⟩
    | succ r => exact ⟨r / y.degree, key _ (Nat.lt_succ_of_le (Nat.div_mul_le_self ..)), Nat.lt_div_mul_add (y.degree_pos my)⟩
  replace b : (r : ℝ) ≤ m * y.degree + y.degree := mod_cast b
  rw [q] at b
  linarith [mul_le_mul_of_nonneg_right b (pos y my), mul_le_mul_of_nonneg_right a e.le]

theorem IsAdditive.slope_eq (hl : IsAdditive .univ l) {C : ℝ} (bound : ∀ y : X.Point, IsMax y → |l y.sheaf| ≤ C * y.degree) {y' : X.Point}
    (hy : x ≤ y) (hy' : x ≤ y') (my : IsMax y) (my' : IsMax y') : l y.sheaf / y.degree = l y'.sheaf / y'.degree := by
  induction x using WellFoundedGT.induction generalizing y y' with | _ x ih
  obtain d | d | d : x.dim = 0 ∨ x.dim = 1 ∨ 2 ≤ x.dim := by omega
  · rw [Point.dim_eq_zero] at d
    rw [d.eq_of_ge hy, d.eq_of_ge hy']
  · obtain ⟨h, hh, gen⟩ := X.exists_polarises_generated
    obtain ⟨s, rfl, hs⟩ : ∃ s : X.Form, s.deg = h ∧ s.val ∉ x.ideal := have ⟨a, m, n⟩ := gen x; ⟨⟨h, a, m⟩, rfl, n⟩
    have D : ((divisor x s).euler 0 : ℝ) ≠ 0 := by
      have a := (isAdditive_euler_real _).twist_curve d hs 1
      have b := x.over.on.coherent.fwdDiff_euler_pos [s.deg] (by simpa using hh.ample) (fun _ m => (Point.dim_anti (x.over.on.supp m)).trans d.le)
        ⟨x, by simp, d⟩ 0
      simp only [List.foldr, fwdDiff, sub_pos, Mod.euler_twist, one_smul] at a b
      exact fun z => b.ne' (by simpa [z] using a)
    have {y} (h : x ≤ y) (m : IsMax y) : l y.sheaf / y.degree = l (divisor x s) / (divisor x s).euler 0 := by
      have lt : x < y := h.lt_of_ne fun e => by simp [e, Point.dim_eq_zero.2 m] at d
      have e := (isAdditive_euler_real (X := X) .univ).smul C
      have a := (e.add hl).slope_le (fun y m => by simpa [y.euler_sheaf m, neg_le_iff_add_nonneg'] using (abs_le.1 (bound y m)).1) d lt m hh hs
      have b := (e.sub hl).slope_le (fun y m => by simpa [y.euler_sheaf m] using (abs_le.1 (bound y m)).2) d lt m hh hs
      simp only [y.euler_sheaf m, smul_eq_mul, Int.cast_natCast] at a b
      rw [div_eq_div_iff (mod_cast (y.degree_pos m).ne') D]
      linarith
    rw [this hy my, this hy' my']
  refine Jacobian.connected d (S := {z | ∀ w, z ≤ w → IsMax w → l y.sheaf / y.degree = l w.sheaf / w.degree}) (fun z xz w zw => ?_) hy hy' my my'
    (fun w h _ => by rw [my.eq_of_le h]) y' le_rfl my'
  obtain ⟨v, wv, mv⟩ := w.exists_isMax
  exact ⟨fun H u wu => H u (zw.trans wu), fun H u zu mu => (H v wv mv).trans (ih z xz (zw.trans wv) zu mv mu)⟩

end RamanujanBound.Variety
