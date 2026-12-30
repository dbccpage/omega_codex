import Gln.GaussianModel.Varieties.Heart.Toric.Main
import Gln.GaussianModel.Cohomology.GenericBundles.KernelFormula

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Theta.Exist
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes.Large GaussianCohomology GaussianVarieties GaussianVarieties.Heart GaussianVarieties.Heart.Graded
open RamanujanBound.Axes (space)
open GaussianCohomology.Angles (unit)
open FormsAsCovers.Hall.Angles.Free (O Fr timesFr timesO Cells cohomologyLength_shift_obj)

variable {R ι κ : Type} [GaussianFoundations.Laurent.OpField R] [Algebra Qbar R] [Fintype ι] [Fintype κ] {r : ℕ} {a b : ℤ} {Y : (space r).Mod R}

theorem sum_arrow : ∑ i : ι, arrow (proj _ i) ≫ arrow (single _ i) = 𝟙 (free R r ι a).obj := by
  simp only [arrow_comp, ← map_sum]; rw [sum_single, arrow_id]

theorem perp_line (h : Y.obj.hl (-a) 0 = 0) : Perp ((line R r).twist a).obj Y := fun f =>
  (cancel_epi (lineIso R r a (-a) (by simp)).hom).1 ((FormsAsCovers.Hall.Angles.Free.eq_zero_of_hrank _ (nonpos_iff_eq_zero.1 ((hrank_le_tgt ..).trans h.le))).trans comp_zero.symm)

theorem perp_free (h : Y.obj.hl (-a) 0 = 0) : Perp (free R r ι a).obj Y := fun f => by
  rw [← Category.id_comp f, ← sum_arrow, Preadditive.sum_comp]
  exact Finset.sum_eq_zero fun i _ => by rw [Category.assoc, perp_line h (_ ≫ f), comp_zero]

theorem full_line [NeZero r] (f : ((line R r).twist a).obj ⟶ ((line R r).twist b).obj) : f ∈ arrow.range := by
  obtain l | l := lt_or_ge b a
  · exact perp_line (hl_twist_line_eq_zero_of_neg (by simp [NeZero.pos r]) (by omega)) f ▸ zero_mem _
  let u := lineIso R r a (-a) (by simp)
  let v := lineIso R r b (-b) (by simp)
  obtain ⟨c, y, e⟩ := Angles.exists_monomials (T := unit R) ⟨inferInstanceAs (Module.Finite R R), inferInstanceAs (Module.Projective R R)⟩ (neg_le_neg l) (u.hom ≫ f ≫ v.inv)
  rw [show f = u.inv ≫ (u.hom ≫ f ≫ v.inv) ≫ v.hom by simp, e, Preadditive.sum_comp, Preadditive.comp_sum]
  refine sum_mem fun m _ => ?_
  obtain ⟨t, e⟩ := Angles.scalar_surjective (c m)
  obtain ⟨p, h⟩ := y m
  let φ := ((Preadditive.leftComp _ u.inv).comp (Preadditive.rightComp _ v.hom)).comp
    ((Preadditive.leftComp _ ((O (space r) R (-a)).map (c m))).comp ((Angles.bundles (space r) R).times a b (unit R)))
  change φ p ∈ _
  induction h using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp only [map_zero, zero_mem]
  | add _ _ _ _ p q => rw [map_add]; exact add_mem p q
  | monomial n z w =>
    rw [show MvPolynomial.monomial n z = z • MvPolynomial.monomial n (1 : ℤ) by rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_zsmul]
    rw [weight_one] at w
    have := lineIso_mul (R := R) (neg_add_cancel a) (neg_add_cancel b) t w (((line R r).P.deg _).smul_mem t (mono_mem (by omega)))
    refine zsmul_mem (AddMonoidHom.mem_range.2 ⟨_, u.eq_inv_comp.2 (v.comp_inv_eq.1 ((Category.assoc ..).trans (this.trans ?_)))⟩) _
    rw [← e]; exact ObjectProperty.hom_ext _ (((space r).of R).map_comp _ _)

theorem full [NeZero r] (f : (free R r ι a).obj ⟶ (free R r κ b).obj) : f ∈ arrow.range := by
  rw [← Category.id_comp f, ← Category.comp_id f, ← sum_arrow, ← sum_arrow]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum]
  refine sum_mem fun j _ => sum_mem fun i _ => ?_
  obtain ⟨g, e⟩ := full_line (arrow (single (fun _ => (line R r).twist a) i) ≫ f ≫ arrow (proj _ j))
  exact ⟨proj _ i ≫ g ≫ single (fun _ => (line R r).twist b) j, by simp [← arrow_comp, e]⟩

theorem faithful_line {f : (line R r).twist a ⟶ (line R r).twist b} (h : arrow f = 0) : lin f 1 = 0 := by
  have o : 1 ∈ ((line R r).twist a).P.deg (-a) := show _ ∈ (toric R r).deg (-a + a) by simpa using (toric R r).one_mem
  obtain l | l := lt_or_ge b a
  · exact line_neg (lin_mem f o) (by omega)
  have i (c) (l : a ≤ c) : IsIso (((space r).toH₀ R (-a)).app ((line R r).twist c).gr) :=
    (NatTrans.isIso_app_iff_of_iso _ (asIso (toLine R r c (-c) (by simp)))).1 (RamanujanBound.Axes.good_iff.1 (Cells.good (𝔸 := space r) (.of R R) (show -c ≤ -a + _ by simp; omega))).1
  have := i a le_rfl; have := i b l
  have e := hrank_of_map_eq_imageLength (𝔸 := space r) ((toGr R r).map f) (-a)
  rw [show ((space r).of R).map _ = 0 from congr($(h).hom), hrank_zero] at e
  have z : moduleLength R ↥((((line R r).twist a).P.deg (-a)).map (lin f)) = 0 := by
    rw [e, erank, ← Jets.moduleLength_map₂ (((line R r).twist b).P.deg (-a)).subtype Subtype.val_injective, ← LinearMap.range_comp, ← LinearMap.range_domRestrict]; rfl
  have p := (regular_line (R := R) (r := r)).1
  exact (eq_of_le_of_realDim_le (bot_le (a := (((line R r).twist a).P.deg (-a)).map (lin f))) (by rw [rdim, z]; exact ENNReal.toReal_nonneg)).ge ⟨_, o, rfl⟩

theorem faithful {f g : free R r ι a ⟶ free R r κ b} (h : arrow f = arrow g) : f = g := by
  classical
  refine sub_eq_zero.1 (free_ext fun i => funext fun j => ?_)
  convert faithful_line (f := single (fun _ => (line R r).twist a) i ≫ (f - g) ≫ proj _ j) (by rw [← arrow_comp, ← arrow_comp, map_sub, h]; simp)
  all_goals rfl

variable (b Y) in
def Conn : Prop := ∀ a ≥ b, ∀ j > 0, Y.obj.hl a j = 0

theorem Conn.exists_cover (h : Conn b Y) (e : a + b + r = 0) : ∃ (n : ℕ) (Z : _) (k : Z ⟶ (free R r (Fin n) a).obj) (p : _ ⟶ Y), IsTri k p ∧ Conn (b + r) Z ∧
    ∀ {ι : Type} [Fintype ι] {c}, c ≤ a → ∀ f : (free R r ι c).obj ⟶ Y, ∃ l, l ≫ p = f := by
  obtain ⟨W, f, -, onto⟩ := FormsAsCovers.Hall.Angles.Free.exists_cover (-a) Y
  obtain ⟨T, u, s, i⟩ := Angles.exists_hull W
  have := Angles.isIso_O (space r) (-a) i
  obtain ⟨n, c, w, sum⟩ := Angles.exists_basis s
  let v := lineIso R r a (-a) (by simp)
  let p : (free R r (Fin n) a).obj ⟶ Y := ∑ l, arrow (proj _ l) ≫ v.inv ≫ (O _ R _).map (w l) ≫ inv ((O _ R _).map u) ≫ f
  have this (l) : arrow (single _ l) ≫ p = v.inv ≫ (O _ R _).map (w l) ≫ inv ((O _ R _).map u) ≫ f := by
    rw [Preadditive.comp_sum, Fintype.sum_eq_single l fun k o => ?_, arrow_comp_assoc, show single _ l ≫ proj _ l = 𝟙 _ by ext; simp [single, proj], arrow_id, Category.id_comp]
    rw [arrow_comp_assoc, show single _ l ≫ proj _ k = 0 by ext; simp [single, proj, o], map_zero, zero_comp]
  have : ((O _ R _).map u ≫ ∑ l, (O _ R _).map (c l) ≫ v.hom ≫ arrow (single (fun _ => (line R r).twist a) l)) ≫ p = f := by
    simp only [Category.assoc, Preadditive.sum_comp, this, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc (O (space r) R (-a)) (c _)]
    rw [← Preadditive.sum_comp, ← Functor.map_sum, sum]; simp
  rw [← this] at onto
  obtain ⟨Z, k, t⟩ := IsTri.cocone p
  obtain ⟨q, t'⟩ := t.rot
  have high (g) (l : b ≤ g) (j) (pos : 0 < j) : (Z⟦(1 : ℤ)⟧).obj.hl g j = 0 := nonpos_iff_eq_zero.1 <|
    (FormsAsCovers.Hall.Angles.Free.homology_length_cone_le t'.isExt g j).trans (by rw [h g l j pos]; exact (zero_add _).trans_le ((hl_large_free_lt_top (by omega) _).2 (by omega)).le)
  have low := Cells.generate (𝔸 := space r) (Y := (Z⟦(1 : ℤ)⟧).obj) (d := -a) (fun g j pos l _ => high g (by simp at l; omega) j pos)
    (FormsAsCovers.Hall.Angles.Free.cohomologyLength_cone_zero t' ((hrank_le_tgt ..).antisymm (onto.ge.trans (hrank_comp_le_right ..))) ((hl_large_free_lt_top (by omega) _).2 (by omega)))
  refine ⟨n, Z, k, p, t, fun g l j pos => ?_, fun l f => t'.lift f (perp_free (low _ (by omega)) _)⟩
  rw [← sub_add_cancel j 1, ← cohomologyLength_shift_obj]
  obtain rfl | n := eq_or_ne j 1
  exacts [low g (by omega), high g (by omega) _ (by omega)]

end Arakelov.Theta.Exist
