import Gln.GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.NearlyExactCohomology
import Gln.GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.Defs
import Gln.GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.ExtensionToComplexes
import Gln.GaussianModel.FormsAsCovers.GenericFibre.Band.Nodes

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Test
open CategoryTheory Limits Real Filter Topology Finset RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing RamanujanBound.Descent FormsAsCovers.Sheaf Rational ZeroObject
open FormsAsCovers.Shear (InHeart)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {r' : ℕ} {𝔸 : Axes 𝒜 r}
  {𝔹 : Axes 𝒜 r'} {R : Type} [Ring R] [BigLength R] {g : G} {a : ℤ} {X Y Z : 𝔸.Mod R}

theorem apply_ext (V : Ordinary 𝒜) (t : IsExt X Y Z) : IsExt (V.apply X) (V.apply Y) (V.apply Z) := by
  induction V generalizing X Y Z with
  | nil => exact t
  | cons x V ih => exact ih (onMod_nine x.hom t)

theorem apply_zero (V : Ordinary 𝒜) (z : IsZero X) : IsZero (V.apply X) := by
  induction V generalizing X with
  | nil => exact z
  | cons x V ih => exact ih ((tri_cone _).isIso_left.1 ((onMod_zero x.left z).isIso (onMod_zero x.right z) _))

theorem cohomologyLength_apply_shift (V : Ordinary 𝒜) (X : 𝔸.Mod R) (n j : ℤ) : (V.apply (X⟦n⟧)).obj.hl 0 j = (V.apply X).obj.hl 0 (j + n) := by
  have z := apply_zero V (isZero_zero (𝔸.Mod R))
  have iso {X Y : 𝔸.Mod R} (e : Nonempty (X ≅ Y)) (j) : X.obj.hl 0 j = Y.obj.hl 0 j := Large.cohomologyLength_congr₂ ((isFin _).ι.mapIso e.some) 0 j
  have step (n j : ℤ) : (V.apply (X⟦n + 1⟧)).obj.hl 0 j = (V.apply (X⟦n⟧)).obj.hl 0 (j + 1) := by
    rw [iso ((apply_ext V ((IsExt.id_zero (X⟦n⟧) (isZero_zero _)).rot.iso₃ (shiftAdd X n 1).symm)).rot.nonempty_iso₂₃ z),
      Large.cohomologyLength_congr₂ (FinPart.shiftIso ..), Large.cohomologyLength_shift₂]
  induction n using Int.induction_on generalizing j with
  | zero => rw [add_zero]; exact iso ((apply_ext V ((IsExt.zero_id (isZero_zero _) _).iso₃ ((shiftFunctorZero _ ℤ).app X))).nonempty_iso₂₃ z) j
  | succ n ih => rw [step, ih]; congr 1; ring
  | pred n ih => rw [← sub_add_cancel j 1, ← step, sub_add_cancel, ih]; congr 1; ring

theorem koszulHomologyLength_le {M : GrMod 𝒜 (Spaces R)} (K : GradedComplex 𝒜 R) {j : ℤ} (e : M.map (isFinite R).ι ≅ (K.homology j).map (toQuot R))
    (ex : ∀ j a, defect 𝔹 (K.X j) (deg 𝔹 g a) (deg 𝔹 g (a + 1)) (deg 𝔹 g (a + 1 + 1)) = 0) {f : ℤ × ℤ → ℝ} (pos : ∀ p, 0 ≤ f p)
    (h : ∀ i n, elen ((K.homology i).obj (deg 𝔹 g n)) = .ofReal (f (i, n))) :
    koszulHomologyLength 𝔹 g M a ≤ loss r' * ∑ p ∈ (Icc (j - (r' + 3)) (j + (r' + 3))).erase j ×ˢ Icc (a - (r' + 5)) (a + (r' + 5)), f p := by
  have k := serreQuotientLength_congr ((koszulMap (𝔸 := 𝔹) (g := g) (a := a) (isFinite R).ι M).symm ≪≫
    ShortComplex.homologyMapIso (koszulIso e.hom fun n _ => (GrMod.isIso_iff e.hom).1 e.isIso_hom _) ≪≫ koszulMap (toQuot R) (K.homology j))
  rw [serreQuotientLength_obj, elength_koszul_homology_eq_defect] at k
  choose I first second using exists_boundaries K
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) (sum_nonneg fun _ _ => pos _)) (k.trans_le ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact defect_le (o := j) (j := j) (Z := (K.cycles ·)) (H := (K.homology ·)) first second (fun j a _ => ex j a) (fun i m z n l => (h i n).trans_le <|
    ENNReal.ofReal_le_ofReal (single_le_sum (f := f) (fun _ _ => pos _) (mk_mem_product (mem_erase.2 ⟨z, mem_Icc.2 m⟩) (mem_Icc.2 l)))) (.inr (.inr rfl))

namespace IsRowTest
variable {C : Type*} [Category C] [Abelian C] [Length C] {b : ℕ} {L : ℝ} {u : GrMod 𝒜 C → ℝ} (h : IsRowTest 𝔹 g b L u) {J : Type} [Fintype J] {d : J → G}
  (rows : ∀ a : ℤ, |a| ≤ b + r' + 5 → ∃ j, d j = deg 𝔹 g a)

variable (u d) in
def _root_.FormsAsCovers.GenericFibreTheory.Test.onModules (X : Modules 𝒜 d C) : ℝ := u ((ofRows 𝒜 d C).obj (NullSerreQuotient.out X))

include h rows

theorem modules : IsWild (Test.onModules u d) (L * #(Icc (-b : ℤ) b)) := by
  refine IsWild.neglect (t := fun X => u ((ofRows 𝒜 d C).obj X)) ⟨mul_nonneg h.1 (by positivity), h.super, h.sum,
    fun f => (h.near ((ofRows 𝒜 d C).map f)).trans ?_⟩
  rw [mul_assoc, ← nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ fun a m => ?_) h.1
  obtain ⟨j, k⟩ := rows a (by grind)
  rw [← k]
  exact (single_le_sum (f := fun j => isoError (((ofRows 𝒜 d C).map f).app (d j))) (by simp) (mem_univ j)).trans_eq
    ((sum_congr rfl fun _ _ => isoError_app ((ofRows 𝒜 d C).map f) _).trans sum_add_distrib)

theorem exists_test {τ : Stability (𝔸.Mod R)} {β c : ℝ} {size : ℝ → ℕ} {W : Labels.Twists τ J β size} (hc : 0 ≤ c)
    (back : ∀ X, τ.mass X ≤ c * τ.mass ((W.T W.last).obj X)) (K : 𝔸.Mod R ⥤ GrMod 𝒜 C) [K.IsHomological]
    (lens : ∀ X a, len ((K.obj X).obj (d a)) = τ.rk 0 ((W.T a).obj X)) (zero : ∀ X, W.Regular X → ∀ a ∈ Icc (-b : ℤ) b, koszulHomologyLength 𝔹 g (K.obj X) a = 0) :
    ∃ t L, Shear.IsTest τ t L ∧ IsWild (Test.onModules u d) L ∧ ∀ X, W.Regular X → u (K.obj X) = t X := by
  have wild := h.modules rows
  generalize L * #(Icc (-b : ℤ) b) = L' at wild
  have := W.small.1; have := wild.1
  have len_K (X) : len ((K ⋙ toModules 𝒜 d C).obj X) = ∑ a, τ.rk 0 ((W.T a).obj X) := sum_congr rfl fun a _ => lens X a
  obtain ⟨t, test, eq⟩ := exists_extension (ν := fun X => u (K.obj X)) (L := L' * (Fintype.card J / β)) back hc (by positivity)
    (fun {X Y Z} ⟨f, p, t⟩ x z => h.add (T := (ShortComplex.mk f p t.zero).map K) (fun a m => by
      obtain ⟨j, k⟩ := rows a (by grind)
      have e {M N : GrMod 𝒜 C} (f : M ⟶ N) : 𝟙 _ ≫ f.app (d j) = (Modules.row 𝒜 d C j).map ((toModules 𝒜 d C).map f) ≫ 𝟙 _ :=
        (Category.id_comp _).trans ((Category.comp_id _).trans (Bands.row_map d j f)).symm
      rw [← k]
      exact ShortComplex.shortExact_of_iso (by exact ShortComplex.isoMk (.refl _) (.refl _) (.refl _) (e (K.map f)) (e (K.map p)))
        ((shortExact_of_tri len_K t x.1 z).map_of_exact (Modules.row 𝒜 d C j))) fun a m => ⟨zero X x a m, zero Z z a m⟩)
    fun {X} _ => by
      have := wild.near (0 : (K ⋙ toModules 𝒜 d C).obj X ⟶ 0)
      rw [wild.zero (isZero_zero _), sub_zero, isoError_eq, len_zero, RamanujanBound.rank_zero] at this
      exact this.trans (by linear_combination L' * len_le_mass len_K X)
  exact ⟨t, _, test.mono (le_max_left _ L'), ⟨le_max_of_le_right this, wild.super, wild.sum, fun f =>
    (wild.near f).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (isoError_nonneg f))⟩, fun _ r => (eq r).symm⟩

end IsRowTest

variable (finer : ∀ i, ∃ n : ℕ, 𝔸.x i ^ n ∈ Ideal.span (.range 𝔹.x))
include finer

theorem defect_cech (K : GradedComplex 𝒜 R) (j) : defect 𝔹 (((𝔸.cech R).obj K).X j) (deg 𝔹 g a) (deg 𝔹 g (a + 1)) (deg 𝔹 g (a + 1 + 1)) = 0 := by
  obtain ⟨ι, _, N, p, s, e, inv⟩ := 𝔸.exists_charts K j
  generalize ((𝔸.cech R).obj K).X j = M at *
  refine (Grand.ParametrisedFamilies.gauge R).eq_zero fun v z => ?_
  have : v = ∑ k, onKoszulIndex r' (s k) _ (onKoszulIndex r' (p k) _ v) := funext fun T => by
    have := congr(((GrMod.eval 𝒜 _ (deg 𝔹 g (a + 1))).map $e).hom (v T))
    rw [Functor.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply] at this
    rw [Finset.sum_apply]; exact this.symm
  rw [this]
  refine Submodule.sum_mem _ fun k _ => ?_
  obtain ⟨i, inv⟩ := inv k
  obtain ⟨u, e⟩ := (kos_exact (𝔸 := 𝔹) (fun _ => good_of_inverts (𝔸.form i) (finer i) inv _) le_rfl (sub_add_cancel ..) (deg_succ 𝔹 g a) (deg_succ ..)
    (onKoszulIndex r' (p k) _ v)).1 (by rw [kos_onKoszulIndex, z, map_zero])
  exact ⟨_, (kos_onKoszulIndex (s k) u).trans (congrArg _ e)⟩

theorem koszulHomologyLength_spaces (V : Ordinary 𝒜) (j X) : koszulHomologyLength 𝔹 g ((V.spaces 𝔸 R j).obj X) a ≤
    loss r' * ∑ p ∈ (Icc (j - (r' + 3)) (j + (r' + 3))).erase j ×ˢ Icc (a - (r' + 5)) (a + (r' + 5)),
      ((V.apply ((FinPart.map (𝔸.twist R (deg 𝔹 g p.2))).obj X)).obj.hl 0 p.1).toReal := by
  have e (j) : ((V.operation 𝔸 R).rows j).obj X.obj ≅ (sections 𝔸 R j).obj ((V.operation 𝔸 R).F.obj X.obj.cx) :=
    ((V.operation 𝔸 R).rows j).mapIso X.obj.complexIso ≪≫ (Localization.fac (W := Rational.weak 𝔸 R) ((V.operation 𝔸 R).F ⋙ sections 𝔸 R j)
      (fun _ _ f h => isIso_sections j _ ((V.operation 𝔸 R).weak f h)) (𝔸.Q R)).app X.obj.cx
  generalize (V.operation 𝔸 R).F.obj X.obj.cx = K at e
  refine koszulHomologyLength_le (M := (V.spaces 𝔸 R j).obj X) (j := j) ((𝔸.cech R).obj K) (e j) (fun j _ => defect_cech finer K j) (fun _ => ENNReal.toReal_nonneg) fun i n => ?_
  rw [ENNReal.ofReal_toReal (Large.cohomologyLength_ne_top₂ (V.apply _).2 _ _), ← V.serreQuotientLength_rows]
  exact (serreQuotientLength_congr ((GrMod.eval 𝒜 _ (deg 𝔹 g n)).mapIso (e i))).symm

theorem limit_regular_of_inHeart {τ : Stability (𝔸.Mod R)} (E : Explicit τ)
    (h : ∀ n ∈ Icc (a - (r' + 5)) (a + (r' + 5)), InHeart τ ((FinPart.map (𝔸.twist R (deg 𝔹 g n))).obj X)) : koszulHomologyLength 𝔹 g (E.limit.obj X) a = 0 := by
  refine (koszulHomologyLength_map (NullSerreQuotient.Q _) (E.family.obj X)).trans (mul_eq_zero_of_right _ (tendsto_nhds_unique (BddFamily.tendsto_len _) ?_))
  have e (i) := (len_congr (koszulMap (𝔸 := 𝔹) (g := g) (a := a) (BddFamily.eval _ _ i) (E.family.obj X))).symm.trans
    (koszulHomologyLength_map (toScaled _ (E.w i)) (((E.V i).spaces 𝔸 R E.j).obj X))
  refine (squeeze_zero (fun _ => len_nonneg _) (fun i => (e i).trans_le (mul_le_mul_of_nonneg_left (koszulHomologyLength_spaces finer ..) (E.w i).2)) ?_).mono_left
    Nat.hyperfilter_le_atTop
  simp only [mul_sum, mul_left_comm _ (loss r' : ℝ)]
  refine (tendsto_finsetSum _ fun p m => ?_).trans_eq (congrArg 𝓝 sum_const_zero)
  have k := (E.tendsto (((FinPart.map (𝔸.twist R (deg 𝔹 g p.2))).obj X)⟦p.1 - E.j⟧)).const_mul (loss r' : ℝ)
  rw [mem_product, mem_erase] at m
  have l : (1 : ℝ) ≤ (p.1 - E.j : ℤ) ∨ ((p.1 - E.j : ℤ) : ℝ) ≤ -1 := mod_cast (by omega : 1 ≤ p.1 - E.j ∨ p.1 - E.j ≤ -1)
  rw [τ.rk_shift, show τ.rk _ _ = 0 from l.elim (fun _ => τ.rk_of_below (h _ m.2).2 (by nlinarith [pi_pos]))
    fun _ => τ.rk_of_above (h _ m.2).1 (by nlinarith [pi_pos])] at k
  simpa only [cohomologyLength_apply_shift, add_sub_cancel, mul_zero] using k

theorem exists_onModules_eq {A C : Type*} [Category.{0} A] [Abelian A] [Linear ℚ A] [SemiLength A] [Category C] [Abelian C] [Length C] {P : Generators A}
    {τ : Stability (𝔸.Mod P.R)} (E : Explicit τ) {J : Type} [Fintype J] (d : J → G) {β c L : ℝ} {size : ℝ → ℕ}
    (W : Labels.Twists τ J β size) (e : ∀ a, W.T a = FinPart.map (𝔸.twist P.R (d a))) (hc : 0 ≤ c) (back : ∀ X, τ.mass X ≤ c * τ.mass ((W.T W.last).obj X))
    (T : (Ultra (hyperfilter ℕ) fun _ => A) ⥤ C) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] [Scales T 1] {b : ℕ}
    {u : GrMod 𝒜 (Limit C (hyperfilter ℕ) E.w) → ℝ} (h : IsRowTest 𝔹 g b L u) (rows : ∀ a : ℤ, |a| ≤ b + r' + 5 → ∃ j, d j = deg 𝔹 g a) :
    ∃ t L, Shear.IsTest τ t L ∧ IsWild (Test.onModules u d) L ∧ ∀ X, W.Regular X → Test.onModules u d ((E.Φ d T).obj ((E.K d).obj X)) = t X := by
  obtain ⟨t, L, test, wild, eq⟩ := h.exists_test rows hc back ((E.limit ⋙ GrMod.mapCoefficientsFunctor 𝒜 E.back) ⋙ GrMod.mapCoefficientsFunctor 𝒜 (Limit.map T (hyperfilter ℕ) E.w))
    (fun X a => (len_obj (Limit.map T (hyperfilter ℕ) E.w) (E.back.obj ((E.limit.obj X).obj (d a)))).trans (by rw [len_obj E.back, E.len_limit, e]; ring))
    fun X reg a m => (koszulHomologyLength_map (Limit.map T (hyperfilter ℕ) E.w) ((E.limit.obj X).map E.back)).trans <| by
      rw [koszulHomologyLength_map E.back, limit_regular_of_inHeart finer E fun n l => ?_, mul_zero, mul_zero]
      rw [mem_Icc] at m l
      obtain ⟨j, k⟩ := rows n (abs_le.2 (by omega))
      rw [← k, ← e]; exact reg.twist j
  exact ⟨t, L, test, wild, eq⟩

end FormsAsCovers.GenericFibreTheory.Test
