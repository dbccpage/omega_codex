import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LimitModels.LimitLength
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Limit

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Far.Lift.Worlds
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology GenericFibreTheory.Rational Robustness.Ranks ZeroObject
open FormsAsCovers.Bound.Flat (Values)
open FormsAsCovers.Tests.Limit (Lim big Tends FamHomotopyCategory IsLocal value mapFamCochainComplex piComplex toPi exists_isLocal exists_strict localClass)
open FormsAsCovers.Shear (sec)
open Language.Thick (coh len_coh)
open Transport.Frame (irreg hasSum_irreg)
open RamanujanBound.Descent (tri_cone ext_cone)
open HomotopyCategory (quotient)
open scoped NNReal Grand.GradedComplexes

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {V U : Values} {s : ℝ≥0} {F X Y Z : 𝔸.Mod V.R} {F' : 𝔸.Mod U.R}

theorem tends_unique {I : Type} {R : I → Type} [∀ i, Ring (R i)] [∀ i, BigLength (R i)] {U c} {E : ∀ i, 𝔸.Large (R i)} {N N' : ∀ L : Lim R U c, 𝔸.Large L.S} :
    Tends E N → Tends E N' → ∀ᶠ L in big R U c, Nonempty (N L ≅ N' L) := by
  rintro ⟨X, x, e, n⟩ ⟨Y, y, e', n'⟩
  have iso {X P : FamHomotopyCategory 𝒜 R} (u : X ⟶ P) (x : IsLocal 𝔸 X) (p : IsLocal 𝔸 P) (h : ∀ i, IsIso ((value 𝔸 (Tests.Limit.ev R i)).map u)) :
      ∀ᶠ L in big R U c, IsIso ((value 𝔸 L.Φ).map u) :=
    ((IsLocal.tends (localClass.ext₃ (ext_cone u) x p) fun _ => .refl _).isZero fun i => ((tri_cone u).map _).isIso_left.1 (h i)).mono fun _ => ((tri_cone u).map _).isIso_left.2
  choose K u s o w _ using fun i => exists_left_fraction (K := (mapFamCochainComplex (Tests.Limit.ev R i)).obj X.as) (L := (mapFamCochainComplex (Tests.Limit.ev R i)).obj Y.as) ((e i).some ≪≫ (e' i).some.symm).hom
  obtain ⟨P, v, p, k⟩ := exists_isLocal 𝔸 ((quotient ..).obj (piComplex K))
  filter_upwards [n, n', iso (X := X) ((quotient ..).map (toPi u) ≫ v) x p fun i => by
      rw [Functor.map_comp]; exact IsIso.comp_isIso' (Eq.subst (motive := IsIso) (w i) (IsIso.comp_isIso' (Iso.isIso_hom _) (o i))) (k i),
    iso (X := Y) ((quotient ..).map (toPi s) ≫ v) y p fun i => by rw [Functor.map_comp]; exact IsIso.comp_isIso' (o i) (k i)] with L ⟨n⟩ ⟨n'⟩ a b
  exact ⟨n.symm ≪≫ @asIso _ _ _ _ _ a ≪≫ (@asIso _ _ _ _ _ b).symm ≪≫ n'⟩

theorem exists_model (F : 𝔸.Mod V.R) : ∃ X : FamHomotopyCategory 𝒜 fun _ : Unit => V.R, ∀ s, Tends (fun _ => F.obj) fun L : Lim _ (pure ()) fun _ => s => (value 𝔸 L.Φ).obj X :=
  let ⟨P, _, l, h⟩ := exists_isLocal 𝔸 ((quotient ..).obj (piComplex fun _ : Unit => F.obj.cx))
  ⟨P, fun _ => IsLocal.tends l fun i => (F.obj.complexIso ≪≫ @asIso _ _ _ _ _ (h i)).symm⟩

def Carry.lim (J : Carry V U) (pos : s ≠ 0) (e : J.c = s) : Lim (fun _ : Unit => V.R) (pure ()) fun _ => s where
  S := U.R
  Φ := Tests.Limit.ev (fun _ => V.R) () ⋙ J.Φ
  exact := Functor.preservesHomology_of_map_exact _ fun _ t => J.exact (t.map (Tests.Limit.ev _ ()))
  κ := J.κ
  tendsto {X _} small fin l := tendsto_const_nhds.congr fun _ => e ▸ J.sees (small ()) fun z => fin (by simpa [show elen (X ()) = ⊤ from z, pos] using l)

theorem eventually_lim (pos : s ≠ 0) {p : Lim (fun _ : Unit => V.R) (pure ()) (fun _ => s) → Prop} (h : ∀ᶠ L in big .., p L) : ∀ᶠ W : LimitModel in valueSystemUltrafilter, ∃ e, p ((W.carry (V, s)).lim pos e) :=
  let ⟨κ, h⟩ := eventually_atTop.1 (eventually_comap.1 h); (eventually_sees V s κ).mono fun _ l => ⟨l.1, h _ l.2 _ rfl⟩

abbrev LimitModel.large (W : LimitModel) (s : ℝ≥0) (F : 𝔸.Mod V.R) : 𝔸.Large W.U.R :=
  (value 𝔸 (Tests.Limit.ev (fun _ => V.R) () ⋙ (W.carry (V, s)).Φ)).obj (exists_model F).choose

open Classical in
def LimitModel.cx (W : LimitModel) (s : ℝ≥0) (F : 𝔸.Mod V.R) : 𝔸.Mod W.U.R := if h : isFin _ (W.large s F) then ⟨_, h⟩ else 0

structure Copy (J : Carry V U) (s : ℝ≥0) (F : 𝔸.Mod V.R) (F' : 𝔸.Mod U.R) : Prop where
  unit : J.c = s
  rows (j : ℤ) : Nonempty ((coh j F).map J.J ≅ coh j F')
  kills {y : Axes.Form 𝒜} : sec y.cen y.g F = 0 → sec y.cen y.g F' = 0

variable [Module ℝ G]

unseal Carry.J in
theorem eventually_finite (pos : s ≠ 0) (F : 𝔸.Mod V.R) : ∀ᶠ W : LimitModel in valueSystemUltrafilter, (W.cx s F).obj = W.large s F ∧ Copy (W.carry (V, s)) s F (W.cx s F) := by
  have t := (exists_model F).choose_spec s
  have all {ι : Type} {p : ι → Lim (fun _ : Unit => V.R) (pure ()) (fun _ => s) → Prop} (h : ∀ i, ∀ᶠ L in big .., p i L) : ∀ᶠ L in big .., ∀ i, p i L := by
    choose κ h using fun i => eventually_atTop.1 (eventually_comap.1 (h i))
    obtain ⟨b, u⟩ := Cardinal.bddAbove_of_small (s := .range κ)
    exact ((eventually_ge_atTop b).comap Lim.κ).mono fun L l i => h i _ ((u ⟨i, rfl⟩).trans l) L rfl
  filter_upwards [eventually_lim pos <| (Tends.chi (E := fun _ => F) t (.of_forall fun _ => le_rfl) fun a =>
      (by_contra fun n => (esum_cohomologyLength_lt_top F.2 a).ne (ite_eq_right n) : ∃ _, _).imp fun _ h _ => h).and <|
    (all fun j => (Generic.eventually_coh (E := fun _ => F) t j).and (Generic.eventually_measures (M := fun _ => coh j F) fun _ => ⟨_, .of_forall fun _ => le_rfl⟩)).and <|
    all fun y : {y : Axes.Form 𝒜 // sec y.cen y.g F = 0} => t.kills fun _ => (kills_iff (f := 𝟙 F)).2 ((Category.id_comp _).trans y.2)] with W ⟨e, ⟨fin, _⟩, iso, kill⟩
  rw [show W.cx s F = ⟨_, fin⟩ from dite_eq_left fin]
  exact ⟨rfl, e, fun j => ((iso j).1 fin (iso j).2).map .symm, fun {y} z => (Category.id_comp _).symm.trans ((kills_iff (f := 𝟙 _)).1 (kill ⟨y, z⟩))⟩

theorem eventually_copy (F : 𝔸.Mod V.R) (s : ℝ≥0 := 1) (pos : s ≠ 0 := by positivity) : ∀ᶠ W : LimitModel in valueSystemUltrafilter, Copy (W.carry (V, s)) s F (W.cx s F) :=
  (eventually_finite pos F).mono fun _ => And.right

theorem eventually_ext (h : IsExt X Y Z) (s : ℝ≥0 := 1) (pos : s ≠ 0 := by positivity) : ∀ᶠ W : LimitModel in valueSystemUltrafilter, IsExt (W.cx s X) (W.cx s Y) (W.cx s Z) := by
  have t (F : 𝔸.Mod V.R) := (exists_model F).choose_spec s
  obtain ⟨_, _, a, b, e⟩ := (t Y).ext fun _ => FinPart.isExt_iff.1 h
  filter_upwards [eventually_lim pos (e.and ((tends_unique a (t X)).and (tends_unique b (t Z)))), eventually_finite pos X, eventually_finite pos Y, eventually_finite pos Z]
    with W ⟨_, e, ⟨a⟩, ⟨b⟩⟩ x y z
  rw [FinPart.isExt_iff, x.1, y.1, z.1]; exact e.of_iso a (.refl _) b

variable [NeZero r] {A : Rich 𝔸} {D : Support A}

namespace Copy
variable {J : Carry V U} (h : Copy J s F F')
include h

theorem len_eq (j a) : len ((coh j F').obj a) = s * len ((coh j F).obj a) :=
  (len_congr ((GrMod.eval _ _ a).mapIso (h.rows j).some)).symm.trans (h.unit ▸ len_obj J.J _)

theorem error_eq (j a b x) : isoError ((coh j F').act a b x) = s * isoError ((coh j F).act a b x) := by
  obtain ⟨e⟩ := h.rows j
  have : rank ((coh j F').act a b x) = rank (J.J.map ((coh j F).act a b x)) :=
    .symm (rank_congr ((GrMod.eval _ _ a).mapIso e) ((GrMod.eval _ _ b).mapIso e) (e.hom.comm a b x).symm)
  simp only [isoError_eq, h.len_eq, this, J.rank_J, h.unit]; ring

theorem size (g) : size g F' = s * size g F := by simp only [Transport.size, h.len_eq, tsum_mul_left, Finset.mul_sum]
theorem chi (a) : F'.obj.chi a = s * F.obj.chi a := by simp only [Large.chi, ← len_coh, h.len_eq, mul_finsum, mul_left_comm]

theorem irreg (a) : irreg F' a = s * irreg F a := (hasSum_irreg F' a).unique (by simpa [h.len_eq] using (hasSum_irreg F a).mul_left (s : ℝ))

theorem lossAt (a b x) : lossAt a b x F' = s * lossAt a b x F := by simp only [← (hasSum_lossAt ..).tsum_eq, h.error_eq, tsum_mul_left]

theorem thin (T a g) : thin T a g F' = s * thin T a g F := by
  simp only [Transport.thin, loss, h.error_eq, tsum_mul_left, Real.mul_iSup_of_nonneg s.coe_nonneg, Finset.mul_sum]

theorem inv {𝒰 : Set (Chart A)} (k : Inv 𝒰 F) : Inv 𝒰 F' := fun c m => isIso_sec.2 fun a => by grw [h.lossAt, isIso_sec.1 (k c m), mul_zero]

theorem nil {y} (k : Nil y F.obj) : Nil y F'.obj := nil_iff_sec.2 ((nil_iff_sec.1 k).imp fun _ => h.kills)

theorem has (k : D.Has F) : D.Has F' :=
  ⟨by simpa [h.thin] using k.thick.const_mul (s : ℝ), h.inv k.inv, fun y m => h.kills (k.kill y m), fun y m => h.nil (k.nil y m)⟩

def near {X : Ops (Sym A) (Spaces V.R)} {e} (n : D.Near X.e F e) : D.Near ((onOps J.J).obj X).e F' (s * e) :=
  let i := (h.rows 0).some.hom
  have comm (a b x) : i.app a ≫ (coh 0 F').act a b x = J.J.map ((coh 0 F).act a b x) ≫ i.app b := (i.comm a b x).symm
  have rk {a} (f : X.obj ⟶ _) : rank (J.J.map f ≫ i.app a) = s * rank f := by rw [rank_comp_mono, J.rank_J, h.unit]
  have onto {a} {f : X.obj ⟶ _} (l : len (cokernel f) ≤ e) : len (cokernel (J.J.map f ≫ i.app a)) ≤ s * e := by
    grw [← l, len_cokernel, len_cokernel, rk, h.len_eq, mul_sub]
  { fst := J.J.map n.fst ≫ i.app _
    snd := J.J.map n.snd ≫ i.app _
    has := h.has n.has
    reg k m := by grw [h.irreg, n.reg k m]
    row := by rw [← J.J.map_comp_assoc, n.row]
    sec x := by rw [Category.assoc, comm, ← J.J.map_comp_assoc, n.sec, J.J.map_comp_assoc]
    frac f m := by simpa [comm] using J.J.congr_map (n.frac f m) =≫ i.app _
    onto := n.onto.imp onto onto
    inj := by grw [rk, J.rank_J, h.unit, n.inj, mul_add] }

end Copy

def limitTest (t : ∀ V : Values, 𝔸.Mod V.R → ℝ) (V : Values) (F : 𝔸.Mod V.R) : ℝ := limUnder valueSystemUltrafilter fun W : LimitModel => t W.U (W.cx 1 F)

variable {t : ∀ V : Values, 𝔸.Mod V.R → ℝ}

theorem limitTest_eq {x : ℝ} (h : ∀ ⦃U J F'⦄, Copy J 1 F F' → t U F' = x) : limitTest t V F = x :=
  (tendsto_nhds_of_eventually_eq ((eventually_copy F).mono fun _ c => h c)).limUnder_eq

variable (h : ∀ V, D.IsTest (t V))
include h

theorem tendsto_test (k : D.Has F) : Tendsto (fun W : LimitModel => t W.U (W.cx 1 F)) valueSystemUltrafilter (𝓝 (limitTest t V F)) :=
  tendsto_valueSystemUltrafilter ((eventually_copy F).mono fun _ c => (le_div_iff₀' huge_pos).2 (((h _).le (c.has k)).trans (c.size _).le))

theorem isTest_limit (V) : D.IsTest (limitTest t V) where
  add X Y Z e x y z := tendsto_nhds_unique_of_eventuallyEq (tendsto_test h y) ((tendsto_test h x).add (tendsto_test h z)) <| by
    filter_upwards [eventually_ext e, eventually_copy X, eventually_copy Y, eventually_copy Z] with W e a b c using (h _).add e (a.has x) (b.has y) (c.has z)
  le X x := le_of_tendsto ((tendsto_test h x).abs.const_mul _) ((eventually_copy X).mono fun _ c => by simpa [c.size] using (h _).le (c.has x))

end FormsAsCovers.Summit.Far.Lift.Worlds
