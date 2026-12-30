import Gln.GaussianModel.Cohomology.Family.Smooth.HomogeneousMatrices
import Gln.GaussianModel.Cohomology.GenericBundles.CokernelPresentation
import Gln.GaussianModel.Cohomology.GenericBundles.Sheaf.ExactComplex
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.ProjectiveSpaceAndLines
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.Twist

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace GaussianCohomology.Family.Smooth
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Hall.Angles.Free GaussianCohomology.Angles GaussianCohomology.Angles.Sheaf
open AddMonoidAlgebra (single)
open MvPolynomial (monomial)
variable {r : ℕ} {R ι κ μ : Type} [Ring R] [Norm R] [Neumann R] [Fintype ι] [Fintype κ] [Fintype μ] {a b c n : ℤ} {p q : Pol R (Fin (r + 1))}
  {α : ι → ℤ} {β : κ → ℤ} {γ : μ → ℤ} {A : Matrix ι κ (Pol R (Fin (r + 1)))} {B : Matrix κ μ (Pol R (Fin (r + 1)))} {X Y : (space r).Mod R}

variable (r R) in
abbrev ln (a : ℤ) := (O (space r) R (-a)).obj (unit R)

variable (r R) in
abbrev fr (α : ι → ℤ) := ⨁ fun s => ln r R (α s)

variable (a b) in
def strict : Pol R (Fin (r + 1)) →+ (line R (fun _ : Fin (r + 1) => (1 : ℤ)) (-a) ⟶ line R (fun _ => 1) (-b)) :=
  (Finsupp.liftAddHom fun m => .mk' (fun c => (Fr _ (-a)).map (ModuleCat.ofHom (.toSpanSingleton R R c)) ≫ (timesFr _ (monomial m 1) (-b) (-a)).app _)
    fun _ _ => by rw [LinearMap.toSpanSingleton_add, ModuleCat.ofHom_add, Functor.map_add, Preadditive.add_comp]).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

omit [Norm R] [Neumann R] in
theorem strict_single (m) (c : R) : strict (r := r) a b (single m c) =
    (Fr _ (-a)).map (ModuleCat.ofHom (.toSpanSingleton R R c)) ≫ (timesFr _ (monomial m 1) (-b) (-a)).app _ := Finsupp.liftAddHom_apply_single ..

variable (a b) in
def act : Pol R (Fin (r + 1)) →+ (ln r R a ⟶ ln r R b) :=
  .mk' (fun p => ObjectProperty.homMk (((space r).of R).map (strict a b p))) fun _ _ =>
    ObjectProperty.hom_ext _ ((((space r).of R).congr_map (map_add ..)).trans ((space r).of R).map_add)

theorem act_single (m) (c : R) : act a b (single m c) = (O (space r) R (-a)).map (scalar c) ≫ (timesO _ R (monomial m 1) (-b) (-a)).app _ :=
  ObjectProperty.hom_ext _ ((((space r).of R).congr_map (strict_single m c)).trans (((space r).of R).map_comp ..))

theorem IsForm.act_mul (h : IsForm (b - a) p) : act a b p ≫ act b c q = act a c (p * q) := by
  induction h with
  | zero => simp
  | add _ _ x y => simp only [add_mul, map_add, Preadditive.add_comp, x, y]
  | @single m x e => induction q using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ x y => simp only [mul_add, map_add, Preadditive.comp_add, x, y]
    | single l y =>
      rw [AddMonoidAlgebra.single_mul_single, act_single, act_single, act_single, Category.assoc, ← NatTrans.naturality_assoc, scalar_mul, Functor.map_comp_assoc]
      exact _ ≫= _ ≫= ((bundles (space r) R).mul c (unit R) (monomial l 1) (MvPolynomial.isWeightedHomogeneous_monomial _ m 1 e)).trans
        (by rw [MvPolynomial.monomial_mul_monomial]; rfl)

theorem act_one : act a a (1 : Pol R (Fin (r + 1))) = 𝟙 _ := by
  rw [AddMonoidAlgebra.one_def, act_single, scalar_one, CategoryTheory.Functor.map_id, Category.id_comp]; exact (bundles (space r) R).one a _

theorem hom_ln_eq_zero_of_cohomologyDim_eq_zero (h : Y.obj.hl (-a) 0 = 0) (f : ln r R a ⟶ Y) : f = 0 := eq_zero_of_hrank f (nonpos_iff_eq_zero.1 ((hrank_le_tgt ..).trans h.le))

theorem act_full (l : a ≤ b + r) (f : ln r R a ⟶ ln r R b) : ∃ p, IsForm (b - a) p ∧ act a b p = f := by
  have zero : ∃ p, IsForm (b - a) p ∧ act (r := r) (R := R) a b p = 0 := ⟨0, .zero, map_zero _⟩
  have add (f g : ln r R a ⟶ ln r R b) : (∃ p, IsForm (b - a) p ∧ act a b p = f) → (∃ p, IsForm (b - a) p ∧ act a b p = g) →
      ∃ p, IsForm (b - a) p ∧ act a b p = f + g := by rintro ⟨p, x, rfl⟩ ⟨q, y, rfl⟩; exact ⟨_, x.add y, map_add ..⟩
  obtain h | h := lt_or_ge b a
  · have : IsEmpty (FormsAsCovers.Hall.Angles.Free.Mon (fun _ : Fin (r + 1) => (1 : ℤ)) (-b) (-a)) := ⟨fun m => by have := m.2.eq (show -a ≤ -b by omega); omega⟩
    rwa [hom_ln_eq_zero_of_cohomologyDim_eq_zero (by rw [cohomologyLength_O_eq_ite _ (by simp; omega)]; simp) f]
  obtain ⟨v, y, rfl⟩ := exists_monomials (T := unit R) ⟨inferInstanceAs (Module.Finite R R), inferInstanceAs (Module.Projective R R)⟩ (neg_le_neg h) f
  refine Finset.sum_induction _ _ add zero fun m _ => ?_
  obtain ⟨c, e⟩ : ∃ c, scalar c = v m := ⟨(v m).hom (1 : R), ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext_ring (one_mul _)))⟩
  obtain ⟨y, d⟩ := y m
  change ∃ p, _ ∧ _ = _ ≫ (bundles (space r) R).times a b _ y
  induction d using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => rwa [map_zero, comp_zero]
  | add _ _ _ _ x y => rw [map_add, Preadditive.comp_add]; exact add _ _ x y
  | monomial l z w =>
    refine ⟨z • single l c, by rw [AddMonoidAlgebra.smul_single]; exact .single _ (w.trans (by ring)), ?_⟩
    rw [show monomial l z = z • monomial l (1 : ℤ) by rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_zsmul, map_zsmul, Preadditive.comp_zsmul, act_single, e]; rfl

omit [Norm R] [Neumann R] in
theorem IsForm.coeff (h : IsForm a p) {m} (n : wt m ≠ a) : p.coeff m = 0 := by
  induction h with
  | zero => rfl
  | add _ _ x y => simp [x, y]
  | single c e => exact Finsupp.single_eq_of_ne (by rintro rfl; exact n e)

theorem IsForm.faithful (h : IsForm (b - a) p) (z : act a b p = 0) : p = 0 := by
  ext m
  by_cases! w : wt m ≠ b - a
  · exact h.coeff w
  have has {m : Fin (r + 1) →₀ ℕ} (w : wt m = b - a) : (Signs.poly (fun _ => (1 : ℤ)) (-b)).Has (-a) (expo m) :=
    Signs.has_poly.2 ⟨m, rfl, by rw [← weight_exponent]; change wt m + _ = _; omega⟩
  have e : gen _ (-a) _ ≫ (strict a b p).app (-a) ≫ coef _ ⟨_, has w⟩ = ModuleCat.ofHom (.toSpanSingleton R R (p.coeff m)) := by
    clear z
    induction h with
    | zero => rw [map_zero]; exact (_ ≫= zero_comp).trans (by ext; simp)
    | add _ _ x y => rw [map_add]; exact (_ ≫= Preadditive.add_comp ..).trans (by rw [Preadditive.comp_add, x, y]; ext; simp)
    | @single l c d =>
      rw [strict_single, timesFr, map_lift, gen_lift_assoc, gen_act, Category.assoc]
      refine (_ ≫= ι_coef ⟨_, has d⟩ ⟨_, has w⟩).trans ?_
      have : expo l = expo m ↔ l = m := by simp [funext_iff, Finsupp.ext_iff]
      ext; by_cases e : l = m <;> simp [this, e]
  have g {c} (l : a ≤ c) := (good_iff.1 (Cells.good (𝔸 := space r) (ModuleCat.of R R) (le_add_ρ _ (neg_le_neg l)))).1
  have := g le_rfl; have := g (c := b) (by rw [wt_eq] at w; omega)
  have o : erank ((strict a b p).app (-a)) = 0 := (hrank_of_map_eq_imageLength (𝔸 := space r) (strict a b p) (-a)).symm.trans (congr(hrank ($z).hom (-a) 0).trans (hrank_zero ..))
  have l := (congrArg erank e).ge.trans ((imageLength_comp_le_right ..).trans ((imageLength_comp_le_left ..).trans o.le))
  simpa using congr($(LinearMap.range_eq_bot.1 (eq_bot_of_null (N := R) (nonpos_iff_eq_zero.1 l))) (1 : R))

variable (α β) in
def mat : Matrix ι κ (Pol R (Fin (r + 1))) →+ (fr r R α ⟶ fr r R β) :=
  .mk' (fun A => biproduct.matrix fun s t => act _ _ (A s t)) fun _ _ => biproduct.hom_ext _ _ fun _ => biproduct.hom_ext' _ _ (by simp)

@[reassoc (attr := simp)] theorem mat_entry (s t) : biproduct.ι (fun s => ln r R (α s)) s ≫ mat α β A ≫ biproduct.π _ t = act _ _ (A s t) := by simp [mat]

theorem fr_ext {f g : fr r R α ⟶ fr r R β}
    (h : ∀ s t, biproduct.ι (fun s => ln r R (α s)) s ≫ f ≫ biproduct.π _ t = biproduct.ι (fun s => ln r R (α s)) s ≫ g ≫ biproduct.π _ t) : f = g :=
  biproduct.hom_ext _ _ fun _ => biproduct.hom_ext' _ _ fun _ => h ..

theorem Graded.mat_mul (h : Graded α β A) : mat α γ (A * B) = mat α β A ≫ mat β γ B := fr_ext fun s t => by
  simp [mat, Matrix.mul_apply, biproduct.lift_desc, (h _ _).act_mul]

theorem mat_full (l : ∀ s t, α s ≤ β t + r) (f : fr r R α ⟶ fr r R β) : ∃ A, Graded α β A ∧ mat α β A = f := by
  choose A g e using fun s t => act_full (l s t) (biproduct.ι (fun s => ln r R (α s)) s ≫ f ≫ biproduct.π _ t)
  exact ⟨A, g, fr_ext fun s t => (mat_entry ..).trans (e s t)⟩

theorem Graded.faithful {A'} (h : Graded α β A) (k : Graded α β A') (e : mat α β A = mat α β A') : A = A' := Matrix.ext fun s t => sub_eq_zero.1 <|
  IsForm.faithful (a := α s) (b := β t) (sub_eq_add_neg (A s t) _ ▸ (h s t).add (by simpa [← AddMonoidAlgebra.one_def] using (k s t).mul (.single (m := 0) (-1) rfl)))
    (by rw [map_sub, ← mat_entry, e, mat_entry, sub_self])

theorem Graded.mul_eq_zero (h : Graded α β A) (k : Graded β γ B) (z : mat α β A ≫ mat β γ B = 0) : A * B = 0 :=
  (h.mul k).faithful (fun _ _ => .zero) (by rw [h.mat_mul, z, map_zero])

theorem cohomologyDim_fr_eq_zero (l : ∀ s, -α s ≤ b + r) {j} (n : j ≠ 0) : (fr r R α).obj.hl b j = 0 := by
  classical exact (cohomologyLength_biproduct₂ ..).trans (Finset.sum_eq_zero fun s _ => cohomologyLength_O_of_ne_zero _ (l s) n)

variable (a Y) in
theorem exists_generators : ∃ (m : ℕ) (f : Fin m → (ln r R a ⟶ Y)), ∀ {X} (u : X ⟶ Y), (∀ i, ∃ v, v ≫ u = f i) → hrank u.hom (-a) 0 = Y.obj.hl (-a) 0 := by
  obtain ⟨W, f, -, h⟩ := exists_cover (-a) Y
  obtain ⟨T, e, s, i⟩ := exists_hull W
  obtain ⟨m, c, w, one⟩ := exists_basis s
  have := isIso_O (space r) (-a) i
  refine ⟨m, fun i => (O _ R _).map (w i) ≫ inv ((O _ R _).map e) ≫ f, fun u l => (hrank_le_tgt ..).antisymm ?_⟩
  choose v l using l
  have : ((O _ R _).map e ≫ ∑ i, (O _ R _).map (c i) ≫ v i) ≫ u = f := by
    simp only [Category.assoc, Preadditive.sum_comp, l]
    simp only [← Functor.map_comp_assoc, ← Preadditive.sum_comp, ← Functor.map_sum, one]; simp
  rw [← h, ← this]; exact hrank_comp_le_right ..

theorem exists_twisted (b : ℤ) : ∃ e : ∀ a, ln r R (a + b) ≅ (FinPart.map ((space r).twist R b)).obj (ln r R a),
    ∀ a c p, (FinPart.map ((space r).twist R b)).map (act a c p) = (e a).inv ≫ act _ _ p ≫ (e c).hom := by
  suffices ∀ d d' : ℤ → ℤ, (d · + b) = d' → ∃ e : ∀ a, O (space r) R (d a) ⟶ O _ R (d' a) ⋙ FinPart.map ((space r).twist R b), (∀ a W, IsIso ((e a).app W)) ∧
      ∀ a c x W, (timesO _ R x _ _).app W ≫ (e a).app W = (e c).app W ≫ (FinPart.map ((space r).twist R b)).map ((timesO _ R x _ _).app W) by
    obtain ⟨e, i, h⟩ := this (fun a => -(a + b)) (-·) (by ext; ring)
    refine ⟨fun a => asIso ((e a).app _), fun a c p => (Iso.eq_inv_comp _).2 (p.induction_linear (by simp) (fun _ _ x y => ?_) fun m x => ?_)⟩
    · simp only [map_add, Functor.map_add, Preadditive.comp_add, Preadditive.add_comp, x, y]
    · simp only [act_single, asIso_hom, Category.assoc, h, Functor.map_comp]; exact ((e a).naturality_assoc (scalar x) _).symm
  rintro d _ rfl
  let J (a) : GrMod.eval (spaceDeg r) (ModuleCat.{0} R) (a + b) ⟶ GrMod.twistF _ _ b ⋙ GrMod.eval _ _ a := 𝟙 _
  refine ⟨fun a => mateO (J (d a)) ((space r).twistOf R b), fun a W => ?_, fun _ _ _ => times_mateO (J _) (J _) _ fun _ => rfl⟩
  dsimp only; generalize d a = a
  have : IsIso ((mate (J a)).app W.obj) := (GrMod.isIso_iff _).2 fun c => by
    have has (d) : (Signs.poly (fun _ : Fin (r + 1) => 1) (a + b)).Has (c + b) d ↔ (Signs.poly (fun _ => 1) a).Has c d := and_congr .rfl (by simp [← add_assoc])
    have e (d) (h : (Signs.poly (fun _ => 1) a).Has c d) : Signs.ι _ _ c d ≫ ((mate (J a)).app W.obj).app c = (Signs.poly (fun _ => 1) (a + b)).ι W.obj (c + b) d := by
      obtain ⟨m, rfl, -⟩ := Signs.has_poly.1 h
      rw [← gen_act, ← gen_act, Category.assoc, ((mate (J a)).app W.obj).comm]
      exact gen_lift_assoc ..
    refine ⟨Signs.desc _ _ (Signs.ι _ _ c), Signs.hom_ext fun d h => ?_, Signs.hom_ext fun d h => ?_⟩
    · rw [← Category.assoc, e d h]; exact Signs.ι_desc ((has d).2 h) _
    · exact (Signs.ι_desc_assoc h ..).trans (e d ((has d).1 h))
  exact (isIso_iff_of_reflects_iso _ (isFin _).ι).1 (IsIso.comp_isIso' (((space r).of R).map_isIso ((mate (J a)).app W.obj)) inferInstance)

theorem rank_map_matrix {C D : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C] [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (F : FormsAsCovers.Hall.Angles.RankFn D) (Φ : C ⥤ D) [Φ.Additive] {X : ι → C} {Y : κ → C} {X' : ι → D} {Y' : κ → D}
    (e : ∀ s, X' s ≅ Φ.obj (X s)) (e' : ∀ t, Y' t ≅ Φ.obj (Y t)) (f : ∀ s t, X s ⟶ Y t) (g : ∀ s t, X' s ⟶ Y' t)
    (h : ∀ s t, Φ.map (f s t) = (e s).inv ≫ g s t ≫ (e' t).hom) : F.r (Φ.map (biproduct.matrix f)) = F.r (biproduct.matrix g) := by
  rw [map_matrix, F.iso_comp, F.comp_iso, ← F.comp_iso (biproduct.matrix g) (biproduct.mapIso e').hom, ← F.iso_comp (biproduct.mapIso e).inv (_ ≫ _)]
  exact congrArg _ (biproduct.hom_ext _ _ fun _ => biproduct.hom_ext' _ _ fun _ => by simp [h])

theorem rank_twist (F : FormsAsCovers.Hall.Angles.RankFn ((space r).Mod R)) :
    F.r ((FinPart.map ((space r).twist R b)).map (mat α β A)) = F.r (mat (α · + b) (β · + b) A) :=
  let ⟨e, h⟩ := exists_twisted (r := r) (R := R) b
  rank_map_matrix F _ (fun s => e (α s)) (fun t => e (β t)) (fun s t => act _ _ (A s t)) (fun s t => act _ _ (A s t)) fun _ _ => h ..

theorem dim_twist (F : FormsAsCovers.Hall.Angles.RankFn ((space r).Mod R)) : F.dim ((FinPart.map ((space r).twist R b)).obj (fr r R α)) = F.dim (fr r R (α · + b)) :=
  F.dim_iso (sumIso .. ≪≫ biproduct.mapIso fun _ => ((exists_twisted b).choose _).symm)

end GaussianCohomology.Family.Smooth
