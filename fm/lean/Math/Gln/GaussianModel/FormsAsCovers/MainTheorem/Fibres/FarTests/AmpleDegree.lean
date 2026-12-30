import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.HilbertPolynomial
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Finite.FinitePlaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.DirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FixedThickness

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres
open CategoryTheory FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Summit.Transport RamanujanBound RamanujanBound.Axes Filter Topology
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Period.Local (euler image)

def resCongr {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r} [Ring R]
    [BigLength R] {E F : 𝔸.Mod R} (y) (e : E ≅ F) : Mods.res y E ≅ Mods.res y F :=
  ObjectProperty.isoMk _ (Descent.coneCongr (f := Descent.times y.cen y.g E.obj) ((isFin _).ι.mapIso e) ((𝔸.twist R y.g).mapIso ((isFin _).ι.mapIso e))
    (Descent.times_comm ..).symm).symm

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h : Deg H} {u : P → ℝ} {E : Y.Cx H}

variable (P) in
def polars : Filter (convex P).Convex := (spaces P).comap Deg

instance : CountableInterFilter (polars P) := by unfold polars spaces; infer_instance

theorem polars_mem (m : u ∈ (convex P).Div) : ∀ᶠ H in polars P, u ∈ Deg H :=
  have h : ∀ᶠ V in spaces P, u ∈ V := CountableGenerateSets.basic (Set.mem_image_of_mem (fun u => {V : Submodule ℝ (P → ℝ) | u ∈ V}) m); h.comap _

theorem nef_theory (c : IsConvex u) (m : u ∈ Deg H) : u ∈ (theory H Y).Nef := ⟨⟨u, m⟩, c, rfl⟩

theorem dom_theory (m : u ∈ Deg H) (dom : (convex P).Dominates H u) : (theory H Y).Dom 1 u := by
  constructor <;> rw [one_smul]
  exacts [nef_theory dom.1 (add_mem (Space.polar H).2 m), nef_theory dom.2 (sub_mem (Space.polar H).2 m)]

theorem deg_le {H' : (convex P).Convex} (m : H.1 ∈ Deg H') : Deg H ≤ Deg H' := fun _ => IsPull.mem_deg (pull := id) ⟨fun p => .inl ⟨p, fun _ => rfl⟩, id⟩ m

theorem exists_polar {p : (convex P).Convex → Prop} (h : ∀ᶠ H in polars P, p H) : ∃ G : P → ℝ, IsConvex G ∧ ∀ H, G ∈ Deg H → p H := by
  obtain ⟨z, hz, l⟩ := h
  obtain ⟨S, a, b, c⟩ := mem_countableGenerate_iff.1 hz
  choose! f m e using a
  choose! g dom using fun A k => Space.exists_dominates (@m A k)
  obtain ⟨G, cG, big⟩ := Tests.exists_dominates (b.image g) (Set.forall_mem_image.2 fun A k => (dom A k).convex)
  refine ⟨G, cG, fun H i => l (c fun A k => e k ▸ deg_le (H := ⟨G, cG⟩) i ?_)⟩
  exact (big _ ⟨A, k, rfl⟩).imp fun _ l => (dom A k).mono l.2

instance : (polars P).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ m => let ⟨G, c, h⟩ := exists_polar m; ⟨_, h ⟨G, c⟩ (Space.polar (Y := convex P) ⟨G, c⟩).2⟩

theorem polars_theory {p : Sheaves P → Prop} (h : ∀ᶠ T in theories P d, p T) : ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} (Y : X.Over) H', Deg H' = Deg H → p (theory H' Y) := by
  obtain ⟨s, sub, count, k⟩ := Space.exists_countable_of_eventually_rich (eventually_theories.1 h)
  filter_upwards [(eventually_countable_ball count).2 fun u m => polars_mem (Space.mem_div (sub m))] with H all X Y H' e
  exact k _ (fun u m => nef_theory (sub m) (e ▸ all u m)) (isTrue_theory ..)

abbrev polarOf (k : IsAmple (Y.all.rich H) h) : (convex P).Convex := ⟨h, k.nef⟩

omit [NeZero d] in
theorem deg_polarOf (k : IsAmple (Y.all.rich H) h) : Deg (polarOf k) = Deg H := le_antisymm (deg_le h.2) (deg_le (k.eventually (Space.polar H)).exists)

theorem exists_changePolarisation (k : IsAmple (Y.all.rich H) h) (thick : Transport.IsThick E) : letI T := theory (polarOf k) Y
    ∃ M : T.Ob, (∀ g : Deg H, euler (T.twist g M) = E.obj.chi g ∧ T.mass (T.twist g M) = size h ((Shear.tw _ _ g).obj E)) ∧
      ∀ ⦃D⦄, T.Eff D → Tendsto (fun δ : ℝ => T.mass (T.cone (δ • D) M)) (𝓝[>] 0) (𝓝 0) := by
  let f := (Y.again.isProper (H := polarOf k) (H' := H) h.2).axes
  let 𝔸 := k.axesOf (fun i => f.ring ((Y.all.axes _).x i)) (fun i => f.mem _ _ ((Y.all.axes _).mem i)) f.central
  have := IsAmple.same (𝔸' := 𝔸) k f.noZero
  let φ : Axes.Hom (Y.all.axes (polarOf k)) 𝔸 := ⟨f.deg, f.ring, f.mem, rfl, fun _ => rfl⟩
  have norm (F : 𝔸.Mod Y.Cᵐᵒᵖ) : (Cox.ob ((image φ).obj F)).mass = size h F := by
    rw [Cox.mass_isoClass, ← size_polar, size_eq_sum, size_eq_sum]
    exact Finset.sum_congr rfl fun n _ => by simp only [row]; congr 2; exact funext (φ.cohomologyLength_push₂ _ _ _)
  refine ⟨Cox.ob ((image φ).obj ((switch 𝔸).obj E)), fun g => ?_, fun D e => ?_⟩
  · have e := (Cox.twist_eq (K := Y.all.cox _) (reg := Y.all.regular _) (g := ⟨g, (deg_polarOf k).ge g.2⟩)).trans
      (Cox.twist_isoClass.symm.trans (Period.Local.twist_image (N := (switch 𝔸).obj E) (φ := φ) _))
    erw [e, Period.Local.euler_ob_eq_chi]
    refine ⟨finsum_congr fun j => ?_, (norm _).trans (((isSize_size h).iso (switchTw g E)).trans (size_switch _))⟩
    exact congrArg (_ * ENNReal.toReal ·) ((φ.cohomologyLength_push₂ Y.Cᵐᵒᵖ _ _ _).trans (by erw [cohomologyLength_twist₂, Same.homologyLength_large_obj, map_zero, zero_add]; rfl))
  obtain ⟨g, pos, rfl⟩ := (Y.all.cox _).of_eff e
  obtain ⟨x, px, big⟩ := ((eventually_gt_atTop 0).and (k.eventually (f.deg g))).exists
  have lim := (thick.tendsto k.nef).comp (tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.mono fun δ (p : 0 < δ) => Set.mem_Ioi.2 (by positivity)⟩ : Tendsto (fun δ => δ * x) (𝓝[>] 0) (𝓝[>] 0))
  refine Asymptotics.IsBigO.trans_tendsto (.of_bound (Transport.cost d 1 * (1 + Transport.cost d 1)) ?_) lim
  filter_upwards [Ioc_mem_nhdsGT (show 0 < 1 / 2 / x by positivity)] with δ ⟨p, l⟩
  rw [le_div_iff₀ px] at l
  have eff : 0 ≤ (δ • g).1 := smul_nonneg p.le pos
  have sends : Period.Local.Sends φ ((Y.all.cox _).form (δ • g)) ⟨δ • f.deg g, Y.all.of _ 1, Filtration.of_mem .., fun y => (Subring.mem_center_iff.1 (Y.all.cen _ 1).2 y).symm⟩ :=
    ⟨rfl, (congrArg f.ring (ite_eq_left eff)).trans 
      (((Y.again.map (H := polarOf k) (H' := H) h.2).alg_of (Y.all.one eff)).trans (congrArg (Y.all.of _) (map_one _)))⟩
  rw [Real.norm_of_nonneg (Sheaves.mass_nonneg ..), Function.comp_apply, Real.norm_of_nonneg (thin_nonneg ..), ← map_smul, Cox.cone_eq]
  have e := Cox.ob_eq_ob_iff_nonempty_iso.1 (Cox.twist_isoClass.symm.trans (Period.Local.twist_image (N := (switch 𝔸).obj E) (φ := φ) (-(δ • g))))
  refine le_of_eq_of_le (b := along h (δ • f.deg g) ((Shear.tw _ _ (-(δ • f.deg g))).obj E)) ?_ ?_
  · erw [Cox.ob_eq_ob_iff_nonempty_iso.2 ⟨resCongr _ e.some⟩, sends.res]
    exact (norm _).trans (((isSize_size h).iso (ObjectProperty.isoMk _
      (Descent.coneObj (Shear.sec (Y.all.cen (δ • f.deg g) 1) (δ • f.deg g) ((Shear.tw _ _ (-(δ • f.deg g))).obj ((switch 𝔸).obj E)))))).trans
      ((size_cone_sec h (δ • f.deg g) (Y.all.cen _ 1) _).trans (((isSize_loss ..).iso (switchTw _ E)).trans (loss_switch ..))))
  have := (Transport.cost_twist_constant_pos d 1).le
  grw [along, loss_tw k.nef (Dom.of_le k.nef (smul_smul δ x h ▸ big.smul p.le) (y := 1) (by linarith)).neg,
    ← along, along_le_thinAt k.nef eff (smul_smul δ x h ▸ big.smul p.le) l, mul_assoc]

omit [NeZero d] in
theorem size_twists (L : (Y.all.axes H).Line) (E : Y.Cx H) (m : ℕ) :
    size h ((Shear.tw _ _ (-(m • L.deg))).obj E) ≤ size h (Descent.cone (Shear.sec L.x L.deg E)) * m + size h E := by
  have s := isSize_size (𝔸 := Y.all.axes H) (R := Y.Cᵐᵒᵖ) h
  have : IsIso (Descent.times L.y L.deg _) := (Y.all.axes H).isIso_toTwist_cone E.obj L.x_mem L.y_mem L.noZero (Descent.tri_cone (Descent.times L.x L.deg E.obj))
  have same : (Shear.tw _ _ L.deg).obj (Descent.cone (Shear.sec L.x L.deg E)) ≅ Descent.cone (Shear.sec L.x L.deg E) :=
    ObjectProperty.isoMk _ (((Y.all.axes H).twist _ _).mapIso (Descent.coneObj _).symm ≪≫ (@asIso _ _ _ _ _ this).symm ≪≫ Descent.coneObj (Shear.sec L.x L.deg E))
  have all (m : ℕ) : size h ((Shear.tw _ _ (-(m • L.deg))).obj (Descent.cone (Shear.sec L.x L.deg E))) = size h (Descent.cone (Shear.sec L.x L.deg E)) :=
    m.rec (s.iso (twZero _ (by simp))) fun m => (s.iso ((Shear.tw ..).mapIso same.symm ≪≫ twAdd _ (by module))).trans
  induction m with
  | zero => exact (s.iso (twZero _ (by simp))).trans_le (by simp)
  | succ m i =>
    grw [s.le₁ ((Descent.ext_cone (Shear.sec L.x L.deg E)).map (Shear.tw ..)), all, s.iso (twAdd (c := -(m • L.deg)) E (by module)), i, Nat.cast_succ]; linarith

end FormsAsCovers.Summit.Fibres
