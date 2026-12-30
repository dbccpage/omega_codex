import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.IntersectionNumbers

noncomputable section

namespace FormsAsCovers.Cover.Thick
open Grand Grand.GradedComplexes Grand.Limit RamanujanBound RamanujanBound.Axes CategoryTheory Limits FormsAsCovers.Tests FormsAsCovers.Tests.Cox FormsAsCovers.Graph Filter
open scoped ENNReal

section
variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  [Module ℝ G] [Ring R] [BigLength R] {M : GrMod 𝒜 (ModuleCat.{0} R)} (fin : isFin _ ((𝔸.of R).obj M))

theorem mass_cone_le (y : Axes.Form 𝒜) {a b : G} (e : a + y.g = b) (mono : ∀ c, Mono (M.act (c + a) (c + b) y.x)) (ga : ∀ n : ℕ, 𝔸.Good M (a + n • 𝔸.h))
    (gb : ∀ n : ℕ, 𝔸.Good M (b + n • 𝔸.h)) : letI N := ((ob (⟨_, fin⟩ : 𝔸.Mod R)).twist b).cone y
    N.mass ≤ (r + 1) * ∑ n ∈ .range (r + 1), (N.twist (n • 𝔸.h)).out.obj.chi 0 := by
  let T (c) : 𝔸.Mod R := ⟨(𝔸.of R).obj (M.twist c), (isFin _).prop_of_iso ((𝔸.twistOf R c).app M) ((Mods.tw c).obj ⟨_, fin⟩).2⟩
  have same : ((ob (⟨_, fin⟩ : 𝔸.Mod R)).twist b).cone y = ob (Mods.res y (T a)) := by
    have : (ob (⟨_, fin⟩ : 𝔸.Mod R)).twist a = ob (T a) := twist_isoClass.trans (ob_eq_ob_iff_nonempty_iso.2 ⟨ObjectProperty.isoMk _ ((𝔸.twistOf R a).app M)⟩)
    rw [← e, add_comm, ← IsomorphismClass.twist_twist, IsomorphismClass.cone_twist, this, cone_isoClass, IsomorphismClass.twist_twist]
    exact twist_isoClass.trans (ob_eq_ob_iff_nonempty_iso.2 ⟨Mods.twZero _ (by simp)⟩)
  let f := (twistMultiplication _ _ y.cen a b).app M
  have : Mono f := ⟨fun u v h => GrMod.hom_ext fun c => (mono c).1 _ _ congr(($h).app c)⟩
  have tri := 𝔸.isTri_of (S := .mk f (cokernel.π f) (by simp)) ⟨ShortComplex.exact_cokernel f⟩
  have iso : (Mods.res y (T a)).obj ≅ (𝔸.of R).obj (cokernel f) := (Descent.coneCongr (.refl _) _ ((Tests.Filtration.times_of 𝔸 M y e).trans (Category.id_comp _).symm)).symm ≪≫
    ((Descent.tri_cone _).cone_unique tri).choose
  have zero (n : ℕ) (j : ℤ) (ne : j ≠ 0) : (Mods.res y (T a)).obj.hl (n • 𝔸.h) j = 0 := by
    rw [Large.cohomologyLength_congr₂ iso]
    obtain l | l := ne.lt_or_gt
    · exact Large.cohomologyLength_of_obj_eq_zero _ _ (.inl l)
    refine nonpos_iff_eq_zero.1 ((Large.cohomologyLength_le_add tri.isExt.rot ..).trans ?_)
    rw [Large.cohomologyLength_shift₂]
    exact (add_le_add (Large.cohomologyLength_of_good₂ (good_twist.2 (add_comm b _ ▸ gb n)) j).le (Large.cohomologyLength_of_good₂ (good_twist.2 (add_comm a _ ▸ ga n)) (j + 1)).le).trans
      (by simp [ne, show j + 1 ≠ 0 by omega])
  have eq (n : ℕ) : (Mods.res y (T a)).obj.chi (n • 𝔸.h) = Mods.row (Mods.res y (T a)) (n • 𝔸.h) := by
    rw [Large.chi, finsum_eq_single _ 0 (by simp +contextual [zero n]), Mods.row, finiteSupportSum, ite_eq_left ⟨0, by simpa using zero n⟩, tsum_eq_single 0 (zero n)]; simp
  simp only [same, mass_isoClass, chi_twist_isoClass, eq]
  exact Mods.norm_le_rows _ fun n l => Finset.single_le_sum (f := fun n : ℕ => Mods.row _ (n • 𝔸.h)) (fun _ _ => Mods.row_nonneg) (Finset.mem_range_succ_iff.2 l)

end

variable {K P : Type} [GaussianFoundations.Laurent.OpField K] [Algebra ℚ K] {d : ℕ}

open Transport ModuleCat.Algebra QuaternionForms Tower in
theorem exists_module {T : Tower K d P} (H : T.space.Convex) (top : ∀ g : Space.under H, ∃ U ∈ T.space.Convex, g ≤ U) :
    ∃ (R : Type) (_ : _root_.Ring R) (_ : Algebra ℚ R) (_ : BigLength R) (M : GrMod (T.whole.deg H) (ModuleCat.{0} R)), (∀ g, elen (M.obj g) ≠ ∞) ∧
      (∀ g : Space.under H, g.1 ∈ T.space.Convex → (∀ n : ℕ, (T.whole.axes H).Good M (g + n • (T.whole.axes H).h)) ∧ (elen (M.obj g)).toReal = T.vol g) ∧
      ∀ a b g : Space.under H, 0 ≤ g.1 → b - a = g → Mono (M.act a b (T.whole.of g 1)) := by
  let W := T.wholeMod
  have z (N : Submodule (Coeff K) T.AmbientModule₃) : N.map (DistribSMul.toLinearMap _ _ T.whole.X.1) = ⊥ :=
    eq_bot_iff.2 (Submodule.map_le_iff_le_comap.2 fun v _ => zero_smul T.Ring v)
  have len (a : Space.under H) : Transport.size Rk ((W.graded H).obj a) = Rk (W.N a) ⊥ :=
    ((Gauge.top_bot_quotient Rk (W.multiples a)).trans (Gauge.top_comap_subtype ..)).trans (by rw [z])
  obtain ⟨ι, _, mem⟩ : ∃ (ι : Type) (_ : Infinite ι), ∀ a, modest Rk ι ((W.graded H).obj a) := ⟨ℕ ⊕ Σ a : Space.under H, W.Part a, inferInstance, fun a =>
    ⟨let ⟨U, ⟨_, u⟩, l⟩ := top a; len a ▸ ne_top_of_le_ne_top ((Rk_limΓ u).trans_ne ENNReal.ofReal_ne_top)
      (Rk.mono (by rintro v (rfl | ⟨_, _, k, p, m⟩); exacts [zero_mem _, limΓ_le k u (p.trans l) m]) bot_le),
      Cardinal.mk_le_of_injective (f := fun x => .inr ⟨a, x⟩) fun _ _ => by simp⟩⟩
  obtain ⟨C, ⟨Φ⟩⟩ := exists_lenCat ℚ (modest (Rk : Gauge (Coeff K)) ι).FullSubcategory
  let E := Transport.inside (modest Rk ι) (W.graded H) mem
  refine ⟨C.enlarge.R, inferInstance, inferInstance, inferInstance, E.map (Φ.toFunctor ⋙ C.enlarge.F), fun _ => (C.enlarge.elen_obj _).trans_ne ENNReal.ofReal_ne_top,
    fun g h => ⟨good_transfer (M := E) (U := (modest Rk ι).ι) (W.good h) _, ?_⟩, fun a b g pos e => ?_⟩
  · obtain ⟨Q, u⟩ := h
    refine (congrArg _ (C.enlarge.elen_obj _)).trans ?_
    rw [ENNReal.toReal_ofReal (len_nonneg _), ← ENNReal.toReal_ofReal (vol_nonneg u), ← Rk_limΓ u, ← show W.N g = _ from Γ_eq u, ← len]
    exact (len_obj Φ.toFunctor _).trans (one_mul _)
  have : Mono (E.act a b (T.whole.of g 1)) := (modest Rk ι).ι.mono_of_mono_map <| (ModuleCat.mono_iff_injective _).2 <| (injective_iff_map_eq_zero _).2 fun x h => by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (W.multiples a) x
    replace h := (Submodule.Quotient.mk_eq_zero _).1 ((W.graded_act (T.whole.one pos) e v).symm.trans h)
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    simpa [Filtration.Mod.multiples, z] using h
  exact (Φ.toFunctor ⋙ C.enlarge.F).map_mono _

variable [Meets d P]

structure IsStructure (T : Sheaves P) (χ : T.Ob → ℝ) (O : T.Ob) : Prop where
  convex {u} : u ∈ T.Nef → IsConvex u
  test (Q) : T.IsTest Q 1 χ
  euler {u} : u ∈ T.Div → χ (T.twist u O) = volume u
  mass_le {U D} : U ∈ T.Nef → U - D ∈ T.Nef → 0 ≤ D →
    T.mass (T.cone D (T.twist U O)) ≤ (d + 2) * ∑ n ∈ .range (d + 2), χ (T.twist (n • T.H) (T.cone D (T.twist U O)))

theorem exists_structure {S : ℕ → Stage K P} {big} (H : (Stage.tower S big).space.Convex) (pos : 0 ≤ H.1) : ∃ (R : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : BigLength R) (O : _),
    IsStructure ((Stage.tower S big).whole.sheaves H R) (fun M => (IsomorphismClass.out M).obj.chi 0) O := by
  obtain ⟨R, _, _, _, M, finite, good, mono⟩ := exists_module H (Space.exists_above (zero_mem _) (by simpa))
  let C := (Stage.tower S big).whole.cox H
  have fin := fin_of_good fun n => ⟨(good 0 (zero_mem _)).1 n, finite _⟩
  refine ⟨R, _, ‹_›, _, ob ⟨_, fin⟩, fun ⟨_, ⟨_, h⟩, e⟩ => e ▸ h.1, C.isTest_chi _, fun m => ?_, ?_⟩
  · obtain ⟨g, rfl⟩ := C.mem_div.1 m
    refine (chi_twist_isoClass ..).trans ((congrArg _ (C.deg_ord g)).trans ?_)
    obtain ⟨p, -, w⟩ := exists_chi_poly _ _ ⟨_, fin⟩ g
    obtain ⟨p', w'⟩ : ∃ p : Polynomial ℝ, ∀ t : ℝ, volume (t • H.1 + g.1) = p.eval t :=
      ⟨∑ i ∈ .range (d + 2), .monomial i (Meets.deg (cl H.1 ^ i * cl g.1 ^ (d + 1 - i) * ((d + 1).choose i : Graph.Cycle P)) / (d + 1).factorial), fun t => by
        simp [Tests.volume, add_pow, _root_.smul_pow, Polynomial.eval_finsetSum, mul_comm (t ^ _), Finset.sum_div, mul_div_right_comm]⟩
    obtain ⟨c, k, -⟩ := g.2
    have same (i : ℤ) (l : c ≤ i) : p.eval (i : ℝ) = p'.eval (i : ℝ) := by
      have e : (g + i • ((Stage.tower S big).whole.axes H).h).1 = (i : ℝ) • H.1 + g.1 := by change g.1 + i • H.1 = _; module
      obtain ⟨a, b⟩ := good _ (by rw [e]; convert add_mem k ((Stage.tower S big).space.Convex.smul_mem (sub_nonneg.2 l) H.2) using 1; module : (g + i • _).1 ∈ _)
      rw [← w, ← w', ← e]; exact (chi_of_good (by simpa only [zero_smul, add_zero] using a 0)).trans b
    obtain rfl := p.eq_of_infinite_eval_eq p' (Set.infinite_of_injective_forall_mem (f := fun i : ℕ => ((⌈c⌉ + i : ℤ) : ℝ)) (fun _ _ => by simp)
      fun i => same _ (Int.ceil_le.1 (by simp)))
    exact Eq.trans (b := volume g.1) (by simpa using (w 0).trans (w' _).symm) rfl
  rintro _ D ⟨b, mb, rfl⟩ ⟨a, ma, e : C.ord a = C.ord b - D⟩ pos
  obtain rfl : C.ord (b - a) = D := by rw [map_sub, e, sub_sub_cancel]
  have := mass_cone_le fin (C.form (b - a)) (a := a) (b := b) (by simp) (fun c => by
    rw [show (C.form (b - a)).x = (Stage.tower S big).whole.of (b - a) 1 from ite_eq_left pos]; exact mono _ _ _ pos (by simp)) (good a ma).1 (good b mb).1
  change (((ob _).twist (C.deg (C.ord b))).cone (C.form (C.deg _))).mass ≤ _ * ∑ n ∈ _,
    ((((ob _).twist (C.deg (C.ord b))).cone (C.form (C.deg _))).twist (C.deg (C.ord (n • ((Stage.tower S big).whole.axes H).h)))).out.obj.chi 0
  simpa only [C.deg_ord, Nat.cast_succ, add_assoc, one_add_one_eq_two] using this

end FormsAsCovers.Cover.Thick
