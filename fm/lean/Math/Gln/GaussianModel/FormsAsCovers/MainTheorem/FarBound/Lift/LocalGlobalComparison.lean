import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.MaximalQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LocalGlobalData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LiftLength

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Far.Lift.Bridge
open CategoryTheory Limits RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport GenericFibreTheory.Rational Robustness.Ranks Real ZeroObject
open FormsAsCovers.Shear (tw sec twAdd)
open Language.Thick (coh)
open Transport.Frame (irreg)
open scoped Grand.GradedComplexes

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  [NeZero r] {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {A : Rich 𝔸} {β : Bridge A} {F N Y Z : 𝔸.Mod R} {T : 𝔸.Mod R → ℝ} {w x : ℝ}

variable (β) in
def cross (h : G) (n : ℕ) (Y : 𝔸.Mod R) : (coh 0 Y).obj (n • h) ⟶ (coh 0 Y).obj (n • β.far.h) := (coh 0 Y).act _ _ (β.y ^ n).x

@[reassoc] theorem cross_comm (h n) (f : Y ⟶ Z) : β.cross h n Y ≫ (cohMap f).app _ = (cohMap f).app _ ≫ β.cross h n Z := (cohMap f).comm ..

section
variable (inv : Inv β.charts Y) {D : Support A} (eq : D.h = β.h)
include inv eq

theorem isIso_cross (n) : IsIso (β.cross D.h n Y) := by
  have := inv.isIso (pow_mem β.mem n)
  rw [cross, β.eq, eq, smul_add]; exact isIso_act (y := (β.y ^ n).cen) (g := (β.y ^ n).g) ..

theorem homologyLength_far_eq (n : ℕ) (j) : Y.obj.hl (n • β.far.h) j = Y.obj.hl (n • D.h) j := by
  have := inv.isIso (pow_mem β.mem n)
  rw [β.eq, eq, smul_add, cohomologyLength_eq, cohomologyLength_eq]; exact congrArg _ (len_congr (@asIso _ _ _ _ _ (isIso_act (X := Y) (y := (β.y ^ n).cen) (g := (β.y ^ n).g) _ j))).symm

theorem charge_far : charge β.far.h Y = charge D.h Y := by simp only [charge, chi, ← add_smul, homologyLength_far_eq inv eq]

theorem angles (θ) : ((β.far.σ R).below θ Y ↔ (D.σ R).below θ Y) ∧ ((β.far.σ R).above θ Y ↔ (D.σ R).above θ Y) := by
  have := inv.isIso (pow_mem β.mem (numbers r).o)
  have i : (tw 𝔸 R ((numbers r).o • D.h)).obj Y ≅ (tw 𝔸 R ((numbers r).o • β.far.h)).obj Y :=
    Functor.mapIso _ (asIso (sec (β.y ^ (numbers r).o).cen (β.y ^ (numbers r).o).g Y)) ≪≫ twAdd (by simp [β.eq, eq, add_comm]) Y
  have k := ((numbers r).same { A, c := { R } }).2 (h := D.h) β.y.cen (X := (tw 𝔸 R ((numbers r).o • D.h)).obj Y) D.ample (nef_of_mem β.mem) β.y.mem
    (isIso_sec.2 (Same.inverts_tw _ (isIso_sec.1 (inv.isIso β.mem)))) θ
  rw [show D.h + β.y.g = β.far.h by rw [β.eq, eq]] at k
  exact ⟨(below_congr i.symm).trans k.1, (above_congr i.symm).trans k.2⟩

end

variable (β T w) in
abbrev low (Y : 𝔸.Mod R) : ℝ := T Y + -(50 * (numbers r).C * w) * lean β.far.h Y

theorem isTest_low (h : β.far.IsTest T) (m : w ∈ Set.Icc 0 (huge r)⁻¹) : (β.far.cls R).IsTest (β.low T w) := h.lean <| by
  have := C_pos (r := r); have := m.1; have p := huge_pos (r := r)
  grw [abs_neg, abs_of_nonneg (by positivity), m.2, mul_inv_le_iff₀ p]; linarith [le_huge (r := r) (n := 1)]

namespace ApproximatingLocalClass
variable (b : β.ApproximatingLocalClass T w)

abbrev J := β.joint b.D b.eq

def Both : ObjectProperty (𝔸.Mod R) := fun Y => (b.J.cls R).Has Y ∧ β.far.Has Y

variable {b}

namespace Both
variable (y : b.Both Y)
include y

theorem inv : Inv β.charts Y := y.1.2.inv.mono Set.subset_union_right
theorem near : (b.D.cls R).Has Y := ⟨y.1.1, y.1.2.1, y.1.2.inv.mono Set.subset_union_left, y.1.2.3, y.1.2.4⟩
theorem far : (β.far.cls R).Has Y := ⟨⟨(angles y.inv b.eq _).2.2 y.1.1.1, (angles y.inv b.eq _).1.2 y.1.1.2⟩, y.2⟩

theorem sum (z : b.Both Z) : b.Both (Y ⊞ Z) := ⟨y.1.sum z.1, (y.far.sum z.far).2⟩

theorem quot (Q : (b.J.cls R).Quot Y) : b.Both Q.N ∧ b.Both Q.M :=
  have lo := (angles (Q.sub.2.inv.mono Set.subset_union_right) b.eq _).1.2 Q.sub.1.2
  have hi := (angles (Q.has.2.inv.mono Set.subset_union_right) b.eq _).2.2 Q.has.1.1
  have k := y.far.gap Q.tri.isExt (Support.loose_sub Q.tri.isExt y.2 (β.none ▸ nofun) lo hi) lo hi
  ⟨⟨Q.sub, k.1.2⟩, Q.has, k.2.2⟩

theorem gap {i : N ⟶ Y} {q : Y ⟶ Z} (t : IsTri i q) (n : Inv b.J.charts N) (lo : (b.D.σ R).below (1 / 5) N) (hi : (b.D.σ R).above (-(7 / 4)) Z) :
    b.Both N ∧ b.Both Z := have k := y.1.gap t.isExt (Support.loose_sub t.isExt y.1.2 n lo hi) lo hi; y.quot ⟨t, k.1, k.2⟩

theorem ν_sub : (b.D.cls R).ν b.t Y - (β.far.cls R).ν (β.low T w) Y = b.t Y - T Y + w * (50 * (numbers r).C * lean b.D.h Y) := by
  simp only [Support.ν_eq, low, lean, charge_far y.inv b.eq]; ring

theorem ν_le (pos : 0 ≤ w) : (β.far.cls R).ν (β.low T w) Y ≤ (b.D.cls R).ν b.t Y := by
  grw [← sub_nonneg, y.ν_sub, ← b.D.size_le_lean y.1.1, ← b.close y.near.2 y.inv y.2, ← neg_le_abs]; simp

theorem frac_zero (n : b.Both N) {f : N ⟶ Y} {q : Y ⟶ Z} (z : f ≫ q = 0) {c : Frac A} (m : c.1 ∈ b.J.charts) : f ≫ frac c Y ≫ q = 0 := by
  rw [reassoc_of% n.1.2.inv.natural y.1.2.inv f m, z, comp_zero]

theorem exists_near (n : b.Both N) (f : N ⟶ Y) :
    ∃ Q : (b.D.cls R).Quot Y, f ≫ Q.q = 0 ∧ (b.D.cls R).corank b.t f ≤ (b.D.cls R).ν b.t Q.M ∧ b.Both Q.N ∧ b.Both Q.M :=
  let ⟨Q, z, le, keep⟩ := b.test.cls.exists_best f n.near y.near
  ⟨Q, z, le, y.gap Q.tri (Support.inv_sub (fun c m => b.J.turns (.inl ⟨c, m, rfl⟩)) Q.tri y.1.2.inv Q.sub.1.2 Q.has.1.1
    fun _ m => keep _ (y.frac_zero n z m)) Q.sub.1.2 Q.has.1.1⟩

theorem exists_far {t} (h : (β.far.cls R).IsTest t) (n : b.Both N) (f : N ⟶ Y) :
    ∃ Q : (b.J.cls R).Quot Y, f ≫ Q.q = 0 ∧ (β.far.cls R).corank t f ≤ (β.far.cls R).ν t Q.M := by
  obtain ⟨Q, z, le, keep⟩ := h.exists_best f n.far y.far
  have inv := Support.inv_sub (σ := β.far.σ R) (fun c m => β.far.turns_of <| ((b.J.small _ (.inl ⟨c, m, rfl⟩)).add
    ((Dom.zero (nef_of_mem β.mem)).smul (inv_pos.2 (huge_pos (r := r))).le)).congr (by simp [β.eq, b.eq])) Q.tri y.1.2.inv Q.sub.1.2 Q.has.1.1
      fun _ m => keep _ (y.frac_zero n z m)
  have i : Inv β.charts Q.N := inv.mono Set.subset_union_right
  have k := y.gap Q.tri inv ((angles i b.eq _).1.1 Q.sub.1.2) ((angles (i.of_le y.inv fun _ m => m.le₃ Q.tri.isExt) b.eq _).2.1 Q.has.1.1)
  exact ⟨⟨Q.tri, k.1.1, k.2.1⟩, z, le⟩

end Both

variable (b)

instance : HasZeroObject b.Both.FullSubcategory := ⟨⟨0, .zero, (β.far.cls R).zero⟩, .of_full_of_faithful_of_isZero b.Both.ι _ (isZero_zero _)⟩
instance : HasBinaryBiproducts b.Both.FullSubcategory := Class.hasBinary Both.sum

instance : HasFiniteBiproducts b.Both.FullSubcategory :=
  have := hasFiniteProducts_of_has_binary_and_terminal (C := b.Both.FullSubcategory)
  .of_hasFiniteProducts

abbrev rows : b.Both.FullSubcategory ⥤ Rep (Spaces R) (Arrows b.D.charts) where
  obj Y := parallelFamily (b.D.act Y.1)
  map {Y Z} f := Support.rowsMap Y.2.near.2 Z.2.near.2 f.hom
  map_id _ := by ext (_ | _) : 2 <;> exact (At 𝔸 R _).map_id _
  map_comp _ _ := by ext (_ | _) : 2 <;> exact (At 𝔸 R _).map_comp ..

instance : b.rows.Additive := ⟨by intros; ext (_ | _) : 2 <;> exact (At 𝔸 R _).map_add⟩

abbrev toFar : b.Both.FullSubcategory ⥤ (β.far.cls R).prop.FullSubcategory := ObjectProperty.ιOfLE fun _ => Both.far

instance : b.toFar.Additive := ⟨rfl⟩

variable {b}

theorem formula_le (h : (β.far.cls R).IsTest (β.low T w)) (pos : 0 ≤ w) {F N Y Z : b.Both.FullSubcategory}
    (spans : (b.D.cls R).Spans (b.D.rule R).A (Y := F.1) (𝟙 _)) (c : N ⟶ Y) {i : F ⟶ Y} {p : Y ⟶ Z} {u s} (zero : i ≫ p = 0) (split : s ≫ p = 𝟙 _)
    (total : u ≫ i + p ≫ s = 𝟙 _) : (β.far.cls R).corank (β.low T w) c.hom - (β.far.cls R).corank (β.low T w) (c ≫ p).hom ≤
      (b.D.rule R).size b.t (cokernel (b.rows.map c)) - (b.D.rule R).size b.t (cokernel (b.rows.map (c ≫ p))) := le_of_forall_gt fun x lt => by
  obtain ⟨Q, z, le⟩ := Y.2.exists_far h N.2 c.hom
  have m := (Y.2.quot Q).2
  obtain ⟨q, e⟩ := cokernel.desc' (b.rows.map c) (b.rows.map p ≫ cokernel.π (b.rows.map (c ≫ p))) (by rw [← Functor.map_comp_assoc, cokernel.condition])
  have : Epi (b.rows.map p) := ((⟨s, split⟩ : SplitEpi p).map b.rows).epi
  have := epi_of_epi_fac e
  obtain ⟨φ, e'⟩ := cokernel.desc' (b.rows.map c) (b.rows.map (Y := ⟨_, m⟩) (ObjectProperty.homMk Q.q))
    (by rw [← Functor.map_comp, ← b.rows.map_zero]; exact congrArg _ (ObjectProperty.hom_ext _ z))
  obtain ⟨S, small, kill⟩ := Rule.exists_quot (s := b.D.rule R) b.test.cls q m.near φ lt
  replace kill := kill ((b.rows.map i ≫ cokernel.π (b.rows.map c)).app .zero)
    (by rw [← NatTrans.comp_app, Category.assoc, e, ← Functor.map_comp_assoc, zero, Functor.map_zero, zero_comp]; rfl)
  rw [← NatTrans.comp_app_assoc, Category.assoc, e'] at kill
  have l := b.test.cls.le_corank (f := i.hom ≫ Q.q) S (spans S.has.unit S.has.1.1 _ (by simpa using kill))
  obtain ⟨P, o, best, n, k⟩ := m.exists_near F.2 (i.hom ≫ Q.q)
  have fac : p.hom ≫ s.hom ≫ Q.q ≫ P.q = Q.q ≫ P.q := by
    have e : u.hom ≫ i.hom + p.hom ≫ s.hom = 𝟙 _ := congr(($total).hom)
    rw [Category.assoc] at o; simpa [o] using e =≫ (Q.q ≫ P.q)
  have last := h.le_corank_of (f := (c ≫ p).hom) N.2.far Z.2.far k.far (s.hom ≫ Q.q ≫ P.q) (by simp [fac, reassoc_of% z])
    fun g hi e => Class.Quot.eq_zero ⟨P.tri, n.far, k.far⟩ hi (Class.Quot.eq_zero ⟨Q.tri, (Y.2.quot Q).1.far, m.far⟩ hi (by simpa [reassoc_of% fac] using p.hom ≫= e))
  linarith only [le, small, l, best, last, n.ν_le pos, h.ν_add P.tri.isExt n.2 m.2 k.2, b.test.cls.ν_quot m.near P, b.test.cls.ν_quot m.near S]

end ApproximatingLocalClass
end FormsAsCovers.Summit.Far.Lift.Bridge
