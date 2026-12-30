import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.TestValue
import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.ThickPartAlongDivisor

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset GenericFibreTheory.Rational Robustness.Ranks
open Language.Thick (coh len_coh)
open Transport.Frame (irreg irreg_nonneg len_le_irreg)
open FormsAsCovers.Shear (tw sec)
open Tests.Mods (res ext_res Avoids avoidsClass avoids_cone avoids_iff row)
open Rate.Roof (Row Rows toRows isIso_toRows)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {R : Type} [Ring R] [BigLength R] {x y : Form 𝒜} {a b c : G}

theorem inv_app {C : Type*} [Category C] [Abelian C] {M N : GrMod 𝒜 C} (φ : M ⟶ N) [IsIso φ] (a) : (inv φ).app a = inv (φ.app a) := (GrMod.eval 𝒜 C a).map_inv φ

theorem exists_rows_twist (X : 𝔸.Large R) (g j) : ∃ e : (Rows 𝔸 R j).obj ((𝔸.twist R g).obj X) ≅ ((Rows 𝔸 R j).obj X).twist g, ∀ a,
    ∃ c : (Row 𝔸 R a j).obj ((𝔸.twist R g).obj X) ≅ (Row 𝔸 R (a + g) j).obj X, c.hom = e.hom.app a ∧
      ∀ z, (Row 𝔸 R a j).map (X.times z g) ≫ c.hom = ((Rows 𝔸 R j).obj X).act a (a + g) z := by
  obtain ⟨K, h, ⟨i⟩⟩ := X.exists_saturated
  let e := (Rows 𝔸 R j).mapIso ((Axes.Model.twist g).on i) ≪≫ (rowsIso (fun a => saturated_twist.2 (h (a + g))) j).symm ≪≫
    (GrMod.mapCoefficientsFunctor 𝒜 (toQuot R)).mapIso ((K.sc j).mapHomologyIso (GrMod.twistF 𝒜 _ g)) ≪≫ (GrMod.twistF 𝒜 _ g).mapIso (rowsIso h j ≪≫ (Rows 𝔸 R j).mapIso i.symm)
  refine ⟨e, fun a => ?_⟩
  have := isIso_toRows (h a) j; have := isIso_toRows (h (a + g)) j; have := isIso_toRows (saturated_twist.2 (h (a + g))) j
  let θ := toRows 𝔸 R j
  let k : (((twistComplex 𝒜 R g).obj K).homology j).obj a ≅ (K.homology j).obj (a + g) := (GrMod.eval 𝒜 _ a).mapIso ((K.sc j).mapHomologyIso (GrMod.twistF 𝒜 _ g))
  refine ⟨(Row 𝔸 R a j).mapIso ((Axes.Model.twist g).on i) ≪≫ (asIso ((θ.app _).app a)).symm ≪≫ (toQuot R).mapIso k ≪≫ asIso ((θ.app K).app (a + g)) ≪≫
    (Row 𝔸 R (a + g) j).mapIso i.symm, by simp [e, rowsIso, inv_app, θ, k], fun z => ?_⟩
  let f := ((toTwistF 𝒜 (ModuleCat.{0} R) z g).mapHomologicalComplex _).app K
  have e₁ : (Row 𝔸 R a j).map (X.times z g) ≫ (Row 𝔸 R a j).map ((Axes.Model.twist g).on i).hom = (Row 𝔸 R a j).map i.hom ≫ (Row 𝔸 R a j).map ((𝔸.Q R).map f) := by
    rw [← Functor.map_comp, ← Functor.map_comp]; exact congrArg _ (Strict.toTwist i)
  have e₂ : (Row 𝔸 R a j).map ((𝔸.Q R).map f) ≫ inv ((θ.app ((twistComplex 𝒜 R g).obj K)).app a) =
      inv ((θ.app K).app a) ≫ (toQuot R).map ((HomologicalComplex.homologyMap f j).app a) := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]; exact (GrMod.congr_app (θ.naturality f) a).symm
  have e₃ : (HomologicalComplex.homologyMap f j).app a ≫ k.hom = (K.homology j).act a (a + g) z := by
    let d := (K.sc j).leftHomologyData
    let d' : ShortComplex.LeftHomologyMapData ((K.sc j).mapNatTrans (toTwistF 𝒜 _ z g)) d (d.map (GrMod.twistF 𝒜 _ g)) :=
      ⟨(toTwistF 𝒜 _ z g).app d.K, (toTwistF 𝒜 _ z g).app d.H, ((toTwistF 𝒜 _ z g).naturality d.i).symm,
        by rw [d.map_f']; exact (toTwistF 𝒜 _ z g).naturality d.f', (toTwistF 𝒜 _ z g).naturality d.π⟩
    have : HomologicalComplex.homologyMap f j ≫ ((K.sc j).mapHomologyIso (GrMod.twistF 𝒜 _ g)).hom = (toTwistF 𝒜 _ z g).app (K.homology j) := by
      rw [d.mapHomologyIso_eq, Iso.trans_hom, Functor.mapIso_symm, Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq]
      exact d'.homologyMap_comm.trans ((toTwistF 𝒜 _ z g).naturality d.homologyIso.hom)
    exact GrMod.congr_app this a
  have e₄ : (toQuot R).map ((K.homology j).act a (a + g) z) ≫ (θ.app K).app (a + g) = (θ.app K).app a ≫ ((Rows 𝔸 R j).obj _).act a (a + g) z := (θ.app K).comm ..
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_hom, asIso_inv]
  rw [← Category.assoc, e₁, Category.assoc, ← Category.assoc _ (inv _), e₂, Category.assoc, ← Functor.map_comp_assoc (toQuot R), e₃, reassoc_of% e₄, IsIso.inv_hom_id_assoc]
  exact (_ ≫= ((Rows 𝔸 R j).map i.inv).comm ..).trans (((Row 𝔸 R a j).mapIso i).hom_inv_id_assoc _)

variable (no : 𝔸.NoZero {x.x, y.x}) (X : 𝔸.Mod R)
include no

theorem isIso_res_act (n : ℤ) (a j) : IsIso ((coh j ((res x X)⟦n⟧)).act a (a + y.g) y.x) ∧ IsIso ((coh j (res x X)).act a (a + y.g) y.x) := by
  have key (E : 𝔸.Mod R) (h : Avoids y E.obj) : IsIso ((coh j E).act a (a + y.g) y.x) := have : IsIso (sec y.cen y.g E) := h.iso.isIso_hom; isIso_act (y := y.cen) a j
  exact ⟨key _ ((avoidsClass y).fin.shift (A := res x X) n (avoids_cone no X.obj)), key _ (avoids_cone no X.obj)⟩

theorem chi_pair (a) : X.obj.chi (a + y.g + x.g) - X.obj.chi (a + y.g) = X.obj.chi (a + x.g) - X.obj.chi a := by
  have e y (E : 𝔸.Mod R) a : (res y E).obj.chi a = E.obj.chi (a + y.g) - E.obj.chi a :=
    eq_sub_of_add_eq' ((chi_additive _ _ a (ext_res y E)).symm.trans (Frame.chi_shift ..))
  rw [← e, ← e, ← sub_eq_zero]
  exact (e y _ a).symm.trans ((chi_additive 𝔸 R a).zero (IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) _ (avoids_iff.1 (avoids_cone no X.obj))))

omit no in
variable (x) in
theorem exists_toFibre : ∃ π : (coh 0 X).twist x.g ⟶ coh 0 (res x X), ∀ a, (coh 0 X).act a (a + x.g) x.x ≫ π.app a = 0 ∧
    len ((coh 0 X).obj (a + x.g)) = rank ((coh 0 X).act a (a + x.g) x.x) + rank (π.app a) ∧ len ((coh 0 (res x X)).obj a) ≤ rank (π.app a) + irreg X a := by
  obtain ⟨e, k⟩ : ∃ e : coh 0 ((tw 𝔸 R x.g).obj X) ≅ (coh 0 X).twist x.g, ∀ a, (cohMap (sec x.cen x.g X)).app a ≫ e.hom.app a = (coh 0 X).act a (a + x.g) x.x :=
    let ⟨e, k⟩ := exists_rows_twist X.obj x.g 0
    ⟨GrMod.isoMk (fun a => ObjectProperty.isoMk _ ((GrMod.eval 𝒜 _ a).mapIso e)) fun _ _ _ => ObjectProperty.hom_ext _ (e.hom.comm ..),
      fun a => (k a).elim fun _ k => ObjectProperty.hom_ext _ (k.1 ▸ k.2 x.cen :)⟩
  obtain ⟨q, t⟩ : ∃ q : _ ⟶ res x X, IsTri (sec x.cen x.g X) q := ⟨ObjectProperty.homMk _, FinPart.isTri_iff.2 (RamanujanBound.Descent.tri_cone _)⟩
  refine ⟨e.inv ≫ cohMap q, fun a => ?_⟩
  rw [← k, GrMod.comp_app, rank_epi_comp (e.inv.app a), rank_comp_mono _ (e.hom.app a), Category.assoc, ← GrMod.comp_app_assoc e.hom, e.hom_inv_id]
  exact ⟨by simpa using app_comp_app t a, (len_congr ((GrMod.eval _ _ a).mapIso e)).symm.trans (len_tri t a), (coker_le t a).trans (add_le_add_right (len_le_irreg one_ne_zero) _)⟩

theorem irreg_res_step (a) : irreg (res x X) (a + y.g) = irreg (res x X) a := by
  have e j : len ((coh j (res x X)).obj (a + y.g)) = len ((coh j (res x X)).obj a) := (len_congr (@asIso _ _ _ _ _ (isIso_res_act no X 0 a j).2)).symm
  exact congrArg₂ (· - ·) ((hasSum_row ..).unique (by simpa only [e] using hasSum_row (res x X) a)) (e 0)

variable [Module ℝ G]

omit no in
theorem irreg_res_le (a) : irreg (res x X) a ≤ irreg X a + irreg X (a + x.g) + (len ((coh 0 X).obj a) - rank ((coh 0 X).act a (a + x.g) x.x)) := by
  have e j : len ((coh j (res x X)).obj a) = len ((coh j X).obj (a + x.g)) - rank ((coh j X).act a (a + x.g) x.x) +
      (len ((coh (j + 1) X).obj a) - rank ((coh (j + 1) X).act a (a + x.g) x.x)) := by
    have k j : Language.Thick.timesRank X x a j = rank ((coh j X).act a (a + x.g) x.x) := hrank_sec X x.cen ..
    simpa only [len_coh, k] using Language.Thick.homologyLength_restriction X x a j
  have := hasSum_le (fun j => ?_) (((hasSum_row (res x X) a).add (hasSum_ite_eq 0 (rank ((coh 0 X).act a (a + x.g) x.x)))).add
    (hasSum_ite_eq (-1) (rank ((coh 0 X).act a (a + x.g) x.x)))) ((hasSum_row X (a + x.g)).add ((Equiv.addRight (1 : ℤ)).hasSum_iff.2 (hasSum_row X a)))
  · unfold irreg; linarith [e 0, rank_le_src ((coh (0 + 1) X).act a (a + x.g) x.x)]
  have le (j : ℤ) : (if j = 0 then rank ((coh 0 X).act a (a + x.g) x.x) else 0) ≤ rank ((coh j X).act a (a + x.g) x.x) := by split; exacts [by subst j; rfl, rank_nonneg _]
  have := le (j + 1)
  simp only [add_eq_zero_iff_eq_neg] at this
  change _ ≤ _ + len ((coh (j + 1) X).obj a)
  linarith [e j, le j]

variable (deg : y.g = x.g) {O : Spaces R}
include deg

theorem pair_ker (φ : O ⟶ (coh 0 X).obj a) (u : φ ≫ (coh 0 X).act a (a + x.g) x.x = 0) (v : φ ≫ (coh 0 X).act a (a + x.g) y.x = 0) : rank φ ≤ irreg X (a + x.g + x.g) := by
  obtain ⟨q, t⟩ : ∃ q : _ ⟶ res x X, IsTri (sec x.cen x.g X) q := ⟨ObjectProperty.homMk _, FinPart.isTri_iff.2 (RamanujanBound.Descent.tri_cone _)⟩
  obtain ⟨⟨δ, t⟩, i, k⟩ := And.intro t.inv (exists_twist X (rfl : a + x.g = _))
  obtain ⟨O', π, _, ψ, e⟩ := (exact_tri t a).exact_up_to_refinements φ (zero_of_comp_mono i.hom ((Category.assoc ..).trans ((φ ≫= k x.cen).trans u)))
  have iso := (isIso_res_act no X (-1) a 0).1
  rw [deg] at iso
  have f := rank_frobenius ψ ((cohMap δ).app a) ((coh 0 X).act a (a + x.g) y.x)
  dsimp only at e
  rw [← Category.assoc, ← e, Category.assoc, v, comp_zero, RamanujanBound.rank_zero, rank_epi_comp, ← (cohMap δ).comm, rank_epi_comp] at f
  linarith [ker_le t (a + x.g), rank_le_src ((cohMap δ).app a), len_congr (@asIso _ _ _ _ _ iso),
    (len_le_irreg (X := (tw 𝔸 R x.g).obj X) (a := a + x.g) (j := -1) (by simp)).trans_eq Frame.irreg_tw]

theorem pair_coker (φ : (coh 0 X).obj (a + x.g + x.g) ⟶ O) (u : (coh 0 X).act (a + x.g) _ x.x ≫ φ = 0) (v : (coh 0 X).act (a + x.g) _ y.x ≫ φ = 0) : rank φ ≤ irreg X a := by
  obtain ⟨π, h⟩ := exists_toFibre x X
  have iso := (isIso_res_act no X 0 a 0).2
  rw [deg] at iso
  have e := congrArg rank (π.comm a (a + x.g) y.x)
  have f := rank_sylvester ((coh 0 X).act (a + x.g) _ y.x ≫ cokernel.π _) (cokernel.desc _ _ u)
  have g := rank_comp_le_left ((coh 0 X).act (a + x.g) _ y.x ≫ cokernel.π _) (cokernel.desc _ _ (h (a + x.g)).1)
  rw [Category.assoc, cokernel.π_desc] at f g
  rw [v, RamanujanBound.rank_zero, len_cokernel] at f
  replace g := (e.trans (rank_comp_mono ..)).symm.trans_le g
  linarith [(h a).2.2, (h (a + x.g)).2.1, rank_le_tgt (π.app (a + x.g)), len_congr (@asIso _ _ _ _ _ iso),
    (congrArg rank (cokernel.π_desc _ _ u)).symm.trans (rank_epi_comp ..)]

variable {X} {Γ A : GrMod 𝒜 (Spaces R)} (v : Γ ⟶ coh 0 X)

omit no deg in
variable (A) in
def spanError₂ (c : G) : ℝ := irreg X c + (len ((coh 0 X).obj c) - rank (v.app c)) + |len (A.obj c) - X.obj.chi c|

omit no deg in
theorem le_spanError₂ (u : Γ ⟶ A) (c) [Mono (u.app c)] : isoError (u.app c) + isoError (v.app c) + irreg X c ≤ 2 * spanError₂ A v c := by
  rw [isoError_eq_sub, isoError_eq_sub, rank_of_mono (u.app c), spanError₂]
  linarith [abs_le.1 (Frame.abs_chi_le X c), le_abs_self (len (A.obj c) - X.obj.chi c), abs_nonneg (len (A.obj c) - X.obj.chi c)]

theorem misfit_le (u : Γ ⟶ A) (mono : Mono (u.app a) ∧ Mono (u.app (a + x.g)) ∧ Mono (A.act a (a + x.g) x.x)) {e} (p : spanError₂ A v a ≤ e) (q : spanError₂ A v (a + x.g) ≤ e) {j : ℕ}
    (affine : len (A.obj (a + j • x.g)) = len (A.obj a) + j * (len (A.obj (a + x.g)) - len (A.obj a))) : spanError₂ A v (a + j • x.g) ≤ 8 * (j + 1) * e := by
  obtain ⟨⟨π, h⟩, _, _, _⟩ := And.intro (exists_toFibre x X) mono
  let k c := len ((coh 0 X).obj c) - rank (v.app c)
  let ρ c := len ((coh 0 (res x X)).obj c) - rank (v.app (c + x.g) ≫ π.app c)
  have ind (j : ℕ) : letI c := a + j • x.g; ρ c ≤ ρ a ∧ k c ≤ k a + j * ρ a ∧ irreg (res x X) c = irreg (res x X) a ∧ irreg X c ≤ irreg X a + j * irreg (res x X) a ∧
      X.obj.chi (c + x.g) - X.obj.chi c = X.obj.chi (a + x.g) - X.obj.chi a ∧ X.obj.chi c = X.obj.chi a + j * (X.obj.chi (a + x.g) - X.obj.chi a) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [succ_nsmul, ← add_assoc]
      generalize a + j • x.g = c at ih
      have iso := (isIso_res_act no X 0 c 0).2
      have s := And.intro (irreg_res_step no X c) (chi_pair no X c)
      rw [deg] at iso s
      have up := rank_comp_le_right (Γ.act (c + x.g) _ y.x) (v.app (c + x.g + x.g) ≫ π.app (c + x.g))
      rw [reassoc_of% v.comm, show (coh 0 X).act (c + x.g) _ y.x ≫ π.app (c + x.g) = _ from π.comm c (c + x.g) y.x, ← Category.assoc, rank_comp_mono] at up
      have f := rank_frobenius (Γ.act c _ x.x) (v.app (c + x.g)) (π.app c)
      rw [reassoc_of% v.comm, v.comm, (h c).1, comp_zero, RamanujanBound.rank_zero] at f
      have i := Frame.irreg_tw.symm.trans_le (irreg_ext (ext_res x X) c)
      unfold k ρ at *; push_cast
      and_intros <;> linarith only [ih, s, up, f, i, (h c).2.1, rank_le_tgt (π.app c), len_congr (@asIso _ _ _ _ _ iso), rank_sylvester (v.app c) ((coh 0 X).act c (c + x.g) x.x)]
  obtain ⟨-, one, -, two, -, three⟩ := ind j
  have facts c := And.intro (abs_le.1 (Frame.abs_chi_le X c)) (And.intro (abs_le.1 (le_refl |len (A.obj c) - X.obj.chi c|)) (rank_le_tgt (v.app c)))
  unfold spanError₂ k at *
  have : Mono (Γ.act a (a + x.g) x.x) := mono_of_mono_fac (u.comm ..)
  have s := rank_sylvester (Γ.act a (a + x.g) x.x) (v.app _)
  grw [rank_of_mono (Γ.act a (a + x.g) x.x), v.comm, rank_comp_le_right] at s
  grw [show ρ a ≤ 2 * e by unfold ρ; linarith only [p, q, facts a, facts (a + x.g), (h a).2.2, rank_sylvester (v.app (a + x.g)) (π.app a)]] at one
  grw [show irreg (res x X) a ≤ 4 * e by
    linarith only [p, q, s, facts a, facts (a + x.g), irreg_res_le (x := x) X a, rank_le_src (v.app a), len_le_of_mono (u.app (a + x.g))]] at two
  have z : |len (A.obj (a + j • x.g)) - X.obj.chi (a + j • x.g)| ≤ |len (A.obj a) - X.obj.chi a| + j * (2 * e) := by
    grw [affine, three, add_sub_add_comm, abs_add_le, ← mul_sub, abs_mul, Nat.abs_cast]
    gcongr; refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [p, q, facts a, facts (a + x.g)]
  linarith only [one, two, z, p, facts a]

end FormsAsCovers.Summit.Far.Line
