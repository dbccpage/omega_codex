import Gln.GaussianModel.AllRanks.Complexes.NullityRules
import Gln.GaussianModel.AllRanks.Complexes.StabilityConditions
import Gln.GaussianModel.Ramanujan.Stability.Heart

noncomputable section
namespace Grand.GradedComplexes
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Filter Real
open RamanujanBound.Descent (cone toCone tri_cone ext_cone)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {Z : Set (Form 𝒜)} {y z w : Form 𝒜} {T E F : 𝔸.Large R} {f : T ⟶ E}

theorem form_ext (a : y.g = z.g) (b : y.x = z.x) : y = z := by cases y; cases z; congr

scoped instance instCommMonoidForm : CommMonoid (Form 𝒜) where
  mul y z := ⟨y.g + z.g, y.x * z.x, SetLike.mul_mem_graded y.mem z.mem, fun b => (y.central b).mul_left (z.central b)⟩
  one := ⟨0, 1, SetLike.one_mem_graded 𝒜, .one_left⟩
  npow n y := ⟨n • y.g, y.x ^ n, y.pow_mem n rfl, fun b => (y.central b).pow_left n⟩
  mul_assoc _ _ _ := form_ext (add_assoc ..) (mul_assoc ..)
  one_mul _ := form_ext (zero_add _) (one_mul _)
  mul_one _ := form_ext (add_zero _) (mul_one _)
  mul_comm y _ := form_ext (add_comm ..) (y.central _)
  npow_zero _ := form_ext (zero_nsmul _) (pow_zero _)
  npow_succ _ _ := form_ext (succ_nsmul ..) (pow_succ ..)

@[simp] theorem mul_g : (y * z).g = y.g + z.g := rfl
@[simp] theorem mul_x : (y * z).x = y.x * z.x := rfl
@[simp] theorem pow_g (n : ℕ) : (y ^ n).g = n • y.g := rfl

def Kills (y : Form 𝒜) (f : T ⟶ E) : Prop := f ≫ E.times y.cen y.g = 0

theorem kills_id : Kills y (𝟙 E) ↔ E.times y.cen y.g = 0 := by rw [Kills, Category.id_comp]

theorem nil_iff : Nil y E ↔ ∃ n : ℕ, Kills (y ^ n) (𝟙 E) := exists_congr fun n => (kills_id (y := y ^ n)).symm

theorem Kills.left (h : Kills y f) (u : F ⟶ T) : Kills y (u ≫ f) := by rw [Kills, Category.assoc, h, comp_zero]

theorem Kills.right (h : Kills y f) (u : E ⟶ F) : Kills y (f ≫ u) := by rw [Kills, Category.assoc, comp_times u, ← Category.assoc, h, zero_comp]

theorem Kills.src (h : Kills y (𝟙 T)) : Kills y f := Category.id_comp f ▸ h.right f

theorem Kills.tgt (h : Kills y (𝟙 E)) : Kills y f := Category.comp_id f ▸ h.left f

@[simp] theorem kills_zero : Kills y (0 : T ⟶ E) := zero_comp

theorem kills_iff_map {a : G} {f : T ⟶ (𝔸.twist R a).obj E} : Kills y f ↔ f ≫ (𝔸.twist R a).map (E.times y.cen y.g) = 0 := by
  rw [← Preadditive.IsIso.comp_right_eq_zero _ (Descent.swap y.g a E).hom, Category.assoc, Descent.map_times]; rfl

theorem kills_twist {a : G} : Kills y ((𝔸.twist R a).map f) ↔ Kills y f := by rw [kills_iff_map, ← Functor.map_comp, Functor.map_eq_zero_iff]; rfl

theorem exists_times_mul (y z : Form 𝒜) (E : 𝔸.Large R) :
    ∃ e : _ ≅ _, E.times (y * z).cen (y * z).g = (E.times y.cen y.g ≫ (𝔸.twist R y.g).map (E.times z.cen z.g)) ≫ e.hom :=
  ⟨_, (Descent.times_mul (x := y.cen) y.mem z.cen (add_comm ..) E).trans (Category.assoc ..).symm⟩

theorem kills_mul : Kills (y * z) f ↔ Kills z (f ≫ E.times y.cen y.g) := by
  obtain ⟨e, h⟩ := exists_times_mul y z E
  rw [kills_iff_map, Kills, h, ← Category.assoc, Preadditive.IsIso.comp_right_eq_zero, Category.assoc]

theorem Kills.of_dvd (h : Kills y f) (d : y ∣ z) : Kills z f := by obtain ⟨w, rfl⟩ := d; rw [kills_mul, h]; exact kills_zero

theorem nil_of_dvd (h : Nil y E) (d : y ∣ z) : Nil z E := nil_iff.2 ((nil_iff.1 h).imp fun n h => h.of_dvd (pow_dvd_pow_of_dvd d n))

theorem nil_of_noZero (h : 𝔸.NoZero (Form.x '' Z)) (k : ∀ z ∈ Z, Nil (y * z) E) : Nil y E := by
  obtain ⟨_, ind⟩ := koszul_induction h
  refine ind R (fun _ E => (∀ z ∈ Z, Nil (y * z) E) → Nil y E) (fun E z _ => ⟨0, z.eq_of_src ..⟩) (fun _ E z m ih k => ?_) E k
  obtain ⟨a, ih⟩ := nil_iff.1 ((ih fun z m => nil_cone' (k z m) _).shift (k := -1))
  obtain ⟨_, t⟩ := (tri_cone (E.times z.cen z.g)).inv
  have key (n : ℕ) (w) (h : Kills (w * z ^ n) (𝟙 E)) : Kills (w * y ^ (a * n)) (𝟙 E) := by
    induction n generalizing w with
    | zero => simpa using h
    | succ n i =>
      rw [pow_succ, ← mul_assoc, kills_mul, kills_iff_map] at h
      obtain ⟨v, e⟩ := (t.map (𝔸.twist R _)).lift _ h
      rw [mul_add_one, add_comm, pow_add, ← mul_assoc]
      exact i _ (by rw [mul_right_comm, kills_mul, ← e]; exact (kills_twist.2 ih.src).left v)
  obtain ⟨n, k⟩ := nil_iff.1 (k z m)
  exact nil_iff.2 ⟨_, pow_add y .. ▸ key n _ (mul_pow y z n ▸ k)⟩

theorem exists_pow_eq_zero (h : 𝔸.NoZero (Form.x '' Z)) :
    ∃ n, ∀ (R : Type) [Ring R] [BigLength R] (E : 𝔸.Large R) (u : End E), (∀ z ∈ Z, Kills z u) → u ^ n = 0 := by
  refine (koszul_induction h).imp fun n ind R _ _ E u k => (Category.id_comp _).symm.trans ?_
  refine ind R (fun n F => ∀ E (u : End E), (∀ z ∈ Z, Kills z u) → ∀ f : F ⟶ E, f ≫ (u ^ n) = 0) (fun _ z _ _ _ _ => z.eq_of_src ..) ?_ E E u k _
  refine fun n F z m ih E u k f => (𝔸.twist R z.g).map_eq_zero_iff.1 ?_
  obtain ⟨v, e⟩ := (tri_cone _).desc _ ((comp_times _).symm.trans ((k z m).left f))
  have := ih _ ((𝔸.twist R z.g).mapEnd E u) (fun z m => kills_twist.2 (k z m)) v
  rw [← map_pow] at this
  rw [pow_succ, End.mul_def, ← Category.assoc, Functor.map_comp, ← e, Category.assoc]
  exact (congrArg _ this).trans comp_zero

variable (𝔸) in
theorem eventually_standard [FineAxes 𝔸] [NeZero r] (T : Finset G) : ∃ v, ∀ s : Scale r, v ≤ s.v → ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R],
    ∃ σ : Stability (𝔸.Mod R), Standard s σ ∧ ∀ g ∈ T, σ.Turns σ.toSlicing (FinPart.map (𝔸.twist R g)).obj s.ε := by
  obtain ⟨g, h⟩ := eventually_atTop.1 (FineAxes.regular (𝔸 := 𝔸))
  obtain ⟨v, ex⟩ := exists_standard r g
  choose w t using 𝔸.eventually_turns
  exact ⟨v + T.sup w, fun s l R _ _ _ => (ex s (by omega) 𝔸 h R).imp fun σ h => ⟨h, fun g m => t g s (by have := T.le_sup (f := w) m; omega) R σ h⟩⟩

variable {σ : Stability (𝔸.Mod R)} {X Y W : 𝔸.Mod R} {a b θ ε : ℝ}

theorem Kills.of_comp {i : X ⟶ Y} {p : Y ⟶ W} (t : IsTri i p) (l : σ.Lowers σ.toSlicing (FinPart.map (𝔸.twist R y.g)).obj ε) (x : σ.below b X)
    (w : σ.above a W) (h : Kills y i.hom) (e : b + ε ≤ a + π := by angles) : Kills y (𝟙 X.obj) :=
  kills_id.2 <| congrArg (·.hom) <| (t.map (FinPart.map (𝔸.twist R y.g))).cancel_left (x.perp ((l w).shift (θ := b) (-1)))
    (u := ObjectProperty.homMk (X.obj.times y.cen y.g)) (v := 0) (ObjectProperty.hom_ext _ (((comp_times _).symm.trans h).trans zero_comp.symm))

theorem Kills.of_comp' {i : X ⟶ Y} {p : Y ⟶ W} (t : IsTri i p) (l : σ.Lowers σ.toSlicing (FinPart.map (𝔸.twist R y.g)).obj ε) (x : σ.below b X) {V : 𝔸.Mod R}
    (w : σ.above a V) {u : W ⟶ V} (h : Kills y (p.hom ≫ u.hom)) (e : b + ε ≤ a + π := by angles) : Kills y u.hom :=
  congrArg InducedCategory.Hom.hom <| t.cancel_right ((x.shift (θ := a - ε) 1).perp (l w)) (u := ObjectProperty.homMk (u.hom ≫ V.obj.times y.cen y.g)) (v := 0)
    (ObjectProperty.hom_ext _ (((Category.assoc ..).symm.trans h).trans comp_zero.symm))

theorem Kills.cuts (l : σ.Lowers σ.toSlicing (FinPart.map (𝔸.twist R y.g)).obj ε) (e : ε ≤ π) (c : σ.Cuts θ X Y W) (h : Kills y (𝟙 Y.obj)) :
    Kills y (𝟙 X.obj) ∧ Kills y (𝟙 W.obj) :=
  let ⟨_, _, t⟩ := c.isExt
  ⟨.of_comp t l c.below c.above h.tgt, .of_comp' t l c.below c.above (u := 𝟙 W) h.src⟩

theorem Kills.induction {P : 𝔸.Mod R → Prop} (ty : σ.Lowers σ.toSlicing (FinPart.map (𝔸.twist R y.g)).obj (π / 8))
    (tz : σ.Lowers σ.toSlicing (FinPart.map (𝔸.twist R z.g)).obj (π / 8)) (t : σ.Lowers σ.toSlicing (FinPart.map (𝔸.twist R (y.g + z.g))).obj (π / 8))
    (hy : ∀ X, Kills y (𝟙 X.obj) → P X) (hz : ∀ X, Kills z (𝟙 X.obj) → P X) (ext : ∀ X Y W, IsExt X Y W → P X → P W → P Y) (X) :
    Kills (y * z) (𝟙 X.obj) → P X := by
  refine σ.thin_induction (P := fun X => Kills (y * z) (𝟙 X.obj) → P X) (w := π / 8) (by positivity) (fun θ X b h => ?_)
    (fun θ X Y W c a b h => have k := h.cuts (y := y * z) t (by angles) c; ext _ _ _ c.isExt (a k.1) (b k.2)) X
  let f : X ⟶ (FinPart.map (𝔸.twist R y.g)).obj X := ObjectProperty.homMk (X.obj.times y.cen y.g)
  obtain ⟨I, p, i, e, m, ti, q, tp⟩ := Slicing.exists_image (θ := θ - π / 2) (tri_cone f) b.below.mono (ty b.above).mono
  obtain ⟨k, tk⟩ := tp.inv
  have lo := (σ.below_lo (θ - π / 2) (cone f)).shift (θ := θ + π / 2) (-1)
  replace e : p.hom ≫ i.hom = X.obj.times y.cen y.g := congr(($e).hom)
  rw [kills_mul, Category.id_comp, ← e] at h
  refine ext _ _ _ tk.isExt (hy _ (.of_comp tk ty lo (ti.isExt.above₁ (ty b.above) (σ.above_hi ..)) ?_))
    (hz _ (.of_comp ti tz (tp.isExt.below₂ b.below (σ.below_lo ..).mono) (σ.above_hi ..) (.of_comp' tk tz lo (ty b.above) h)))
  rw [Kills, ← e, (FinPart.isTri_iff.1 tk).zero_assoc, zero_comp]

theorem mem_nullOn_mul [FineAxes 𝔸] {ζ} (a : ζ ∈ nullOn 𝔸 {y}) (b : ζ ∈ nullOn 𝔸 {z}) : ζ ∈ nullOn 𝔸 {y * z} := by
  rintro P ⟨R, _, _, _, E, fin, nil, e⟩
  obtain rfl : hilbert ⟨E, fin⟩ = P := DFunLike.coe_injective e
  obtain ⟨n, h⟩ := nil_iff.1 (nil _ rfl)
  have : NeZero r := ⟨FineAxes.ne_zero 𝔸⟩
  obtain ⟨v, ex⟩ := eventually_standard 𝔸 {n • y.g, n • z.g, n • y.g + n • z.g}
  obtain ⟨σ, -, t⟩ := ex ⟨1 / 10, by simp, le_rfl, 0, v⟩ le_rfl R
  replace t g m := ((t g m).mono (show 1 / 10 ≤ π / 8 by linarith [two_le_pi])).above
  exact Kills.induction (y := y ^ n) (z := z ^ n) (P := fun X => ζ • hilbert X = 0) (t _ (by simp)) (t _ (by simp)) (t _ (by simp))
    (fun X k => a _ (isClass_hilbert X fun _ e => e ▸ nil_iff.2 ⟨n, k⟩)) (fun X k => b _ (isClass_hilbert X fun _ e => e ▸ nil_iff.2 ⟨n, k⟩))
    (fun _ _ _ t a b => by simp only [hilbert_additive t, smul_add, a, b, add_zero]) _ (mul_pow y z n ▸ h)

end Grand.GradedComplexes
