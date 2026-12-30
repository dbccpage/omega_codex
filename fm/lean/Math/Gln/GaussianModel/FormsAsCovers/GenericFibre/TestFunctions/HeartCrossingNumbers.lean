import Gln.GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.CrossingNumbers
import Gln.GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.Main
import Gln.GaussianModel.FormsAsCovers.GenericFibre.Band.RegularModuleImage
import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.HeartExistence

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Test
open CategoryTheory Limits Real Filter Topology Finset RamanujanBound RamanujanBound.Axes RamanujanBound.Descent Rational Bands
open FormsAsCovers.Shear (InHeart tw)
open FormsAsCovers.Hall.Angles.Regular (Divisible eq_of_eval_intCast_eq)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {r' : ℕ} {𝔸 : Axes 𝒜 r}
  {𝔹 : Axes 𝒜 r'} {R : Type} [Ring R] [BigLength R] {d : Divisible 𝔸} {F X : 𝔸.Mod R} {c : ℝ}

variable (d) in
def IsPoint (X : 𝔸.Mod R) (c : ℝ) : Prop := ∀ q, X.obj.chi (d.deg q) = c

theorem additive_chi (a : G) : TriAdditive fun X : 𝔸.Mod R => X.obj.chi a := by apply chi_additive

theorem chi_tw (p q : ℚ) : ((tw 𝔸 R (d.deg p)).obj X).obj.chi (d.deg q) = X.obj.chi (d.deg (q + p)) := by simp [Large.chi]

open Polynomial in
theorem exists_point {q} (h : F.obj.chi (d.deg q) ≠ 0) : ∃ (X : 𝔸.Mod R) (c : ℝ), c ≠ 0 ∧ IsPoint d X c := by
  obtain ⟨p, -, e⟩ := d.exists_poly F
  replace h : p ≠ 0 := by rintro rfl; simp [e] at h
  induction p using degree_lt_wf.induction generalizing F with | _ p ih
  by_cases z : taylor 1 p - p = 0
  · have per : Function.Periodic p.eval 1 := fun x => by simpa [taylor_eval] using congrArg (eval x) (sub_eq_zero.1 z)
    have k : p = C (p.eval 0) := eq_of_eval_intCast_eq fun n => by simpa using per.int_mul_eq n
    exact ⟨F, p.eval 0, fun z => h (by rw [k, z, map_zero]), fun q => (e q).trans ((congrArg _ k).trans eval_C)⟩
  refine ih _ ((degree_sub_lt_left (degree_taylor p 1) (by simpa) (by simp)).trans_eq (degree_taylor p 1)) (F := cone (0 : F ⟶ (tw 𝔸 R (d.deg 1)).obj F)) (fun q => ?_) z
  have := additive_chi (d.deg q) (ext_cone (0 : F ⟶ (tw 𝔸 R (d.deg 1)).obj F))
  simp only [chi_tw, e, Rat.cast_add, Rat.cast_one] at this
  rw [eval_sub, taylor_eval]; linarith

theorem IsPoint.onMod (h : IsPoint d X c) {A : Mat_ (Deg 𝒜)} (mem : ∀ i, (A.X i).g ∈ d.deg '' Set.Ici 0) :
    IsPoint d (((onMod 𝔸 R).obj A).obj X) (c * Fintype.card A.ι) := fun q => by
  have add := additive_chi (𝔸 := 𝔸) (R := R) (d.deg q)
  have sum (n) (f : Fin n → 𝔸.Mod R) (h : ∀ i, (f i).obj.chi (d.deg q) = c) : (⨁ f).obj.chi (d.deg q) = c * n := by
    induction n with
    | zero => simpa using add.zero ((IsZero.iff_id_eq_zero (⨁ f)).2 (biproduct.hom_ext _ _ nofun))
    | succ n ih => exact ((add.iso (finIso f)).trans (add.biprod ..)).trans (by rw [ih _ fun _ => h _, h]; push_cast; ring)
  refine (add.iso (matSum (Rational.onMod 𝔸 R ⋙ (evaluation _ _).obj X) A ≪≫ (biproduct.reindex (Fintype.equivFin A.ι).symm _).symm)).trans (sum _ _ fun i => ?_)
  obtain ⟨p, -, e⟩ := mem ((Fintype.equivFin A.ι).symm i)
  exact (add.iso ((onModIso 𝔸 R _).app X)).trans (by rw [← e]; exact (chi_tw p q).trans (h _))

theorem IsPoint.apply {V : Ordinary 𝒜} {n : ℤ → ℕ} (h : IsPoint d X (c * altSum (n ·))) (fin : n.support.Finite) (mem : V.IsIn (d.deg '' Set.Ici 0)) :
    IsPoint d (V.apply X) (c * altSum (count V n ·)) := by
  induction V generalizing X n with
  | nil => exact h
  | cons x V ih =>
    obtain ⟨⟨a, b⟩, mem⟩ := List.forall_mem_cons.1 mem
    refine ih (X := cone (((Rational.onMod 𝔸 R).map x.hom).app X)) (n := count [x] n) (fun q => ?_) (finite_count _ fin) mem
    have e := additive_chi (d.deg q) (ext_cone (((Rational.onMod 𝔸 R).map x.hom).app X))
    have k (c : ℝ) : (fun j => c * n j).support.Finite := fin.subset fun j => by simp
    simp only [h.onMod a q, h.onMod b q] at e
    simp only [count, Nat.cast_add, mul_comm (n _), Nat.cast_mul]
    rw [altSum_add (a := fun j => _ * n (j + 1)) ((k _).preimage (add_left_injective 1).injOn) (k _), altSum_const_mul, altSum_const_mul,
      altSum_shift (n ·), zpow_one]
    linarith

theorem rk_shift_eq {τ : Stability (𝔸.Mod R)} (h : InHeart τ X) (j : ℤ) : τ.rk 0 (X⟦j⟧) = if j = 0 then Shear.rank τ X else 0 := by
  rw [τ.rk_shift]; split_ifs with z
  · simpa [z] using Shear.rk_heart h
  obtain l | l : (1 : ℝ) ≤ j ∨ (j : ℝ) ≤ -1 := mod_cast (by omega : 1 ≤ j ∨ j ≤ -1)
  exacts [τ.rk_of_below h.2 (by nlinarith [pi_pos]), τ.rk_of_above h.1 (by nlinarith [pi_pos])]

theorem norm_le_of_heart {τ : Stability (𝔸.Mod R)} {t : 𝔸.Mod R → ℝ} (add : TriAdditive t) (h : ∀ X, InHeart τ X → ‖t X‖ ≤ c * τ.mass X) (X) :
    ‖t X‖ ≤ c * τ.mass X := by
  have n : IsNorm fun X => ‖t X‖ + τ.mass X := ⟨fun {A _ C} e => by rw [add e]; linarith [norm_add_le (t A) (t C), τ.isNorm.le_add e],
    fun X => by simp [add.shift], fun {X} => ⟨fun z => τ.isNorm.eq_zero.1 (by linarith [norm_nonneg (t X), τ.mass_nonneg X]),
      fun z => by simp [add.zero z, τ.mass_zero z]⟩⟩
  linarith [Shear.le_mass_of_heart (σ := τ) (C := c + 1) n (fun X k => by linarith [h X k]) X]

variable [Module ℝ G] [Algebra ℚ R] {A : Tests.Ample 𝔸} (H : Heart R d A)

theorem exists_back [NeZero r] {s : Scale r} {σ : Stability (𝔸.Mod R)} (st : Standard s σ) (g : G) :
    ∃ c ≥ 0, ∀ X, H.τ.mass X ≤ c * H.τ.mass ((tw 𝔸 R g).obj X) := by
  obtain ⟨C, _, size⟩ := H.size
  obtain ⟨K, _, le⟩ := Shear.exists_mass_tw_le (s := s) 𝔸 (-g)
  have := zero_le_one.trans s.one_le_C
  refine ⟨C * s.C * K * s.C * C, by positivity, fun X => ?_⟩
  grw [(size X).1, st.norm_le, ← σ.mass_iso (Shear.twAdd (add_neg_cancel g) X ≪≫ ObjectProperty.isoMk _ ((𝔸.twistZero R).app X.obj)), le R σ st,
    st.mass_le, (size _).2]
  exact le_of_eq (by ring)

theorem tendsto_euler {q} (h : F.obj.chi (d.deg q) ≠ 0) : Tendsto (fun i => H.E.w i * euler (H.E.V i) H.E.j) atTop (𝓝 1) := by
  obtain ⟨X, c, z, h⟩ := exists_point h
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => (le_div_iff₀ (abs_pos.2 z)).2 ?_)
    (((tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (H.τ.mass X)).div_const |c|).trans_eq (by simp)))
  have add := (TriAdditive.const_mul (fun _ _ _ t => additive_chi 0 (apply_ext (H.E.V i) t) :
    TriAdditive fun X : 𝔸.Mod R => ((H.E.V i).apply X).obj.chi 0) (H.E.w i * (-1) ^ H.E.j)).sub (Shear.isTest_rank H.τ).1
  refine le_of_eq_of_le ?_ (norm_le_of_heart add (fun X h => ?_) X) <;> beta_reduce
  · have e := IsPoint.apply (n := Pi.single 0 1) (c := c) (X := X) (d := d) (by rwa [altSum_eq_sum (s := {0}) (by simp +contextual), sum_singleton, zpow_zero,
      Pi.single_eq_same, Nat.cast_one, mul_one, mul_one]) ((Set.finite_singleton 0).subset Pi.support_single_subset) (H.degrees i) 0
    rw [map_zero] at e
    rw [Real.dist_eq, ← abs_mul, Real.norm_eq_abs, e, H.points X c h, euler]; congr 1; ring
  obtain ⟨N, z⟩ := Large.exists_degrees ((H.E.V i).apply X).2 0
  refine le_trans ?_ (H.total i X (insert H.E.j (Icc (-N : ℤ) N)))
  refine le_trans (le_of_eq ?_) ((abs_sum_le_sum_abs (fun j => (-1) ^ H.E.j * (-1) ^ j *
    (H.E.w i * (((H.E.V i).apply X).obj.hl 0 j).toReal - H.τ.rk 0 (X⟦j - H.E.j⟧))) _).trans (sum_le_sum fun _ _ => by simp))
  rw [Real.norm_eq_abs, show Large.chi _ _ = _ from altSum_eq_sum (s := insert H.E.j (Icc (-N : ℤ) N)) fun j m => by rw [z j (by grind)]; rfl]
  simp only [mul_sub, sum_sub_distrib, rk_shift_eq h, sub_eq_zero, mul_ite, mul_zero, sum_ite_eq', mem_insert_self, ite_true, ← mul_zpow, mul_sum]
  congr 2
  exacts [sum_congr rfl fun _ _ => by ring, by simp]

theorem tendsto_test {C : Type*} [Category C] [Abelian C] [SemiLength C] {R' : Type} [Ring R'] [BigLength R'] {U : C ⥤ ModuleCat.{0} R'} [U.Additive]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U] (hU : ∀ X, elen (U.obj X) = .ofReal (len X)) {E : C ⥤ Spaces R} [E.Additive]
    [PreservesFiniteLimits E] [PreservesFiniteColimits E] [Scales E 1] {Up : Set G} {N : GrMod 𝒜 C} (real : Realises Up E N F) (o : Ordinarily Up N H.E)
    (up : ∀ a ∈ Up, ∀ q ≥ 0, a + d.deg q ∈ Up) {q} (ne : F.obj.chi (d.deg q) ≠ 0) {g b L t} (h : IsRowTest 𝔹 g b L t)
    (rows : ∀ a : ℤ, |a| ≤ b + r' + 5 → deg 𝔹 g a ∈ Up ∧ InHeart H.τ ((tw 𝔸 R (deg 𝔹 g a)).obj F))
    (same : ∀ M, Twisted (d.deg '' Set.Ici 0) N M → t M = t N)
    (reg : ∀ a : ℤ, |a| ≤ b + r' + 4 → ∀ M, Twisted (d.deg '' Set.Ici 0) N M → koszulHomologyLength 𝔹 g M a = 0) :
    Tendsto (fun i => H.E.w i * t (o.B.map (BddFamily.eval _ _ i ⋙ ofScaled C (H.E.w i)))) atTop (𝓝 (t N)) := by
  refine .congr (fun i => congrArg _ (h.congr (o.ι i) fun a m => o.iso i _ (rows a (by rw [mem_Icc] at m; exact abs_le.2 (by omega))).1).symm) ?_
  rw [← one_mul (t N)]
  refine h.tendsto_plain hU H.degrees (fun i => (H.E.w i).2) same reg (fun i s out => ?_) ((tendsto_one_div_add_atTop_nhds_zero_nat.mul_const
    (∑ a ∈ Icc (-(b + r' + 5 : ℕ) : ℤ) (b + r' + 5 : ℕ), H.τ.mass ((tw 𝔸 R (deg 𝔹 g a)).obj F))).trans_eq (by rw [zero_mul])) (tendsto_euler H ne)
  simp only [size, mul_sum]
  refine sum_comm.trans_le (sum_le_sum fun a m => le_of_eq_of_le (sum_congr rfl fun j n => ?_) (H.total i _ s))
  obtain ⟨mem, heart⟩ := rows a (by rw [mem_Icc] at m; exact abs_le.2 (by omega))
  obtain ⟨φ, iso, -⟩ := real.exists_term (V := H.E.V i) (fun x m a n => have k {g} : g ∈ d.deg '' Set.Ici 0 → a + g ∈ Up := fun ⟨q, p, e⟩ => e ▸ up a n q p
    ⟨fun _ => k ((H.degrees i x m).1 _), fun _ => k ((H.degrees i x m).2 _)⟩) j
  have e := ((len_obj E _).symm.trans (len_congr (@asIso _ _ _ _ _ (iso _ mem)))).trans (congrArg ENNReal.toReal ((H.E.V i).serreQuotientLength_rows j F _))
  rw [rk_shift_eq heart, ite_eq_right (by grind), sub_zero, abs_of_nonneg (by positivity), ← e, one_mul]
  all_goals rfl

end FormsAsCovers.GenericFibreTheory.Test
