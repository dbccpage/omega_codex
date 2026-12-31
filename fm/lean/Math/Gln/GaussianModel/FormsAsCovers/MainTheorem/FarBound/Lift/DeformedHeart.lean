import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.JoinsAndMeets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.Sylvester

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u v
namespace FormsAsCovers.Summit.Far.Lift.Class
open CategoryTheory Limits RamanujanBound RamanujanBound.Slicing Real Robustness.Ranks ZeroObject

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {s : Class D} {t : D → ℝ} {N X Y Z : D} {x : ℝ}

def Has.all (y : s.Has Y) : s.Quot Y := ⟨.id_zero Y (isZero_zero D), y, .zero⟩

theorem Quot.mass_le (Q : s.Quot Y) : s.σ.mass Q.M ≤ 50 * s.σ.mass Y := by
  grw [← s.σ.norm_Z_le Y, ← s.σ.proj_le (-1)]
  linarith [mass_le_proj (θ := -1) Q.sub.1.mono, mass_le_proj (θ := -1) Q.has.1.mono, s.σ.proj_additive (-1) Q.tri.isExt, s.σ.mass_nonneg Q.N]

theorem Quot.eq_zero (Q : s.Quot Y) {g : Q.M ⟶ Z} (hi : s.σ.above (-(7 / 4)) Z) (z : Q.q ≫ g = 0) : g = 0 :=
  have := pi_gt_three
  Q.tri.cancel_right ((Q.sub.1.2.shift 1 (θ := -2)).perp hi) (by simp [z])

theorem Quot.isZero (Q : s.Quot Y) (z : Q.q = 0) : IsZero Q.M := (IsZero.iff_id_eq_zero _).2 (Q.eq_zero Q.has.1.1 (by simpa))

theorem Quot.exists_quot (y : s.Has Y) (Q : s.Quot Y) (S : s.Quot Q.M) : ∃ (N : _) (i : N ⟶ Y), IsTri i (Q.q ≫ S.q) ∧ s.Has N := by
  obtain ⟨N, i, k⟩ := IsTri.cocone (Q.q ≫ S.q)
  obtain ⟨_, _, o, -⟩ := Q.tri.octahedral_cocone S.tri k
  exact ⟨N, i, k, (y.gap k.isExt (s.left k.isExt y.unit S.has.unit) (o.isExt.below₂ Q.sub.1.2 S.sub.1.2) S.has.1.1).1⟩

theorem exists_image (f : X ⟶ Y) (x : s.T X) (low : s.σ.below (1 / 5) X) (y : s.Has Y) : ∃ (Q : s.Quot Y) (p : X ⟶ Q.N) (C : _) (k : Q.N ⟶ C),
    p ≫ Q.i = f ∧ IsTri p k ∧ s.σ.below (-(7 / 4)) C ∧ ∀ {Z} (q : Y ⟶ Z), s.σ.above (-(7 / 4)) Z → f ≫ q = 0 → Q.i ≫ q = 0 := by
  obtain ⟨C, g, a⟩ := IsTri.cone f
  have b := s.σ.isTri (-(7 / 4)) C; have c := s.right a.isExt x y.unit
  obtain ⟨N, i, k⟩ := IsTri.cocone (g ≫ s.σ.hiπ (-(7 / 4)) C)
  obtain ⟨p, _, o, e, -⟩ := a.octahedral_cocone b k
  have n := y.gap k.isExt (s.left k.isExt y.unit (s.right b.isExt (s.cut _ c) c)) (o.isExt.below₂ low (s.σ.below_lo ..).mono) (s.σ.above_hi ..)
  refine ⟨⟨k, n.1, n.2⟩, p, _, _, e, o, s.σ.below_lo .., fun q high z => ?_⟩
  obtain ⟨w, e⟩ := o.desc (i ≫ q) (by rwa [reassoc_of% e])
  rw [← e, (s.σ.below_lo ..).perp high le_rfl w, comp_zero]

theorem IsTest.exists_pair (h : s.IsTest t) (x : s.Has X) (y : s.Has Y) (g : X ⟶ Y) (Q : s.Quot X) (S : s.Quot Y) :
    ∃ (Q' : s.Quot X) (S' : s.Quot Y), s.ν t Q.M + s.ν t S.M ≤ s.ν t Q'.M + s.ν t S'.M ∧
      (∀ {N} (k : N ⟶ X), s.σ.below (1 / 5) N → (k ≫ Q'.q = 0 ↔ k ≫ Q.q = 0 ∧ k ≫ g ≫ S.q = 0)) ∧
      ∀ {Z} (q : Y ⟶ Z), s.σ.above (-(7 / 4)) Z → (S'.i ≫ q = 0 ↔ S.i ≫ q = 0 ∧ Q.i ≫ g ≫ q = 0) := by
  have := pi_lt_d2
  obtain ⟨I, p, _, _, e, a, low, least⟩ := exists_image (Q.i ≫ g ≫ S.q) Q.sub.unit Q.sub.1.2 S.has
  obtain ⟨f, a⟩ := a.inv
  obtain ⟨K, W, i, u, b, k, high, le⟩ := h.exists_kernel a (low.shift _) Q.sub I.sub
  obtain ⟨N, j, c, n⟩ := S.exists_quot y I
  obtain ⟨_, _, d⟩ := IsTri.cone (i ≫ f)
  obtain ⟨M, q, l⟩ := IsTri.cone ((i ≫ f) ≫ Q.i)
  obtain ⟨_, _, o₁, -⟩ := b.exists_octahedron a d
  obtain ⟨_, _, o₂, -⟩ := d.exists_octahedron Q.tri l
  have m := (x.gap l.isExt k.unit k.1.2 (o₂.isExt.above₂ (o₁.isExt.above₂ high.mono I.sub.1.1) Q.has.1.1)).2
  refine ⟨⟨l, k, m⟩, ⟨c, n, I.has⟩, by linarith [h.ν_quot x Q, h.ν_quot S.has I, h.ν_add l.isExt k.2 x.2 m.2], fun w low => ⟨fun z => ?_, fun z => ?_⟩,
    fun w up => ⟨fun z => ?_, fun z => ?_⟩⟩
  · obtain ⟨w, rfl⟩ := l.lift w z
    simp [Q.tri.zero, ← e, a.zero_assoc]
  · obtain ⟨w, rfl⟩ := Q.tri.lift w z.1
    have := pi_gt_three
    obtain ⟨w, rfl⟩ := a.lift w (I.tri.cancel_left (low.perp (I.has.1.1.shift (-1) (θ := 1))) (by simpa [e] using z.2))
    obtain ⟨w, rfl⟩ := b.lift w (low.perp high le_rfl _)
    simpa using w ≫= l.zero
  · obtain ⟨w, rfl⟩ := c.desc w z
    simp [S.tri.zero_assoc, ← reassoc_of% e, I.tri.zero_assoc]
  · obtain ⟨w, rfl⟩ := S.tri.desc w z.1
    obtain ⟨w, rfl⟩ := I.tri.desc w (least w up (by simpa using z.2))
    simpa using c.zero =≫ w

theorem Quot.trans (Q : s.Quot Y) {f : X ⟶ Y} {g : Y ⟶ Z} (a : f ≫ Q.q = 0) (b : Q.i ≫ g = 0) : f ≫ g = 0 := by
  obtain ⟨f, rfl⟩ := Q.tri.lift f a; simp [b]

variable (s t) in
def corank (f : X ⟶ Y) : ℝ := ⨆ Q : {Q : s.Quot Y // f ≫ Q.q = 0}, s.ν t Q.1.M

theorem corank_le {f : X ⟶ Y} (y : s.Has Y) (l : ∀ Q : s.Quot Y, f ≫ Q.q = 0 → s.ν t Q.M ≤ x) : s.corank t f ≤ x :=
  have : Nonempty {Q : s.Quot Y // f ≫ Q.q = 0} := ⟨y.all, comp_zero⟩
  ciSup_le fun Q => l Q Q.2

variable (s) in
def prop : ObjectProperty D := s.Has

instance : HasZeroObject s.prop.FullSubcategory := ⟨⟨0, .zero⟩, .of_full_of_faithful_of_isZero s.prop.ι _ (isZero_zero D)⟩

theorem hasBinary {p : ObjectProperty D} (sum : ∀ {X Y}, p X → p Y → p (X ⊞ Y)) : HasBinaryBiproducts p.FullSubcategory := ⟨fun X Y =>
  hasBinaryBiproduct_of_total ⟨⟨X.1 ⊞ Y.1, sum X.2 Y.2⟩, p.homMk biprod.fst, p.homMk biprod.snd, p.homMk biprod.inl, p.homMk biprod.inr,
    p.hom_ext biprod.inl_fst, p.hom_ext biprod.inl_snd, p.hom_ext biprod.inr_fst, p.hom_ext biprod.inr_snd⟩ (p.hom_ext biprod.total)⟩

instance : HasBinaryBiproducts s.prop.FullSubcategory := hasBinary Has.sum

instance : HasFiniteBiproducts s.prop.FullSubcategory :=
  have := hasFiniteProducts_of_has_binary_and_terminal (C := s.prop.FullSubcategory)
  .of_hasFiniteProducts

namespace IsTest
variable (h : s.IsTest t)
include h

theorem le_corank {f : X ⟶ Y} (Q : s.Quot Y) (z : f ≫ Q.q = 0) : s.ν t Q.M ≤ s.corank t f :=
  le_ciSup (f := fun Q : {Q : s.Quot Y // f ≫ Q.q = 0} => s.ν t Q.1.M)
    ⟨2 * (50 * s.σ.mass Y), Set.forall_mem_range.2 fun Q => by grw [h.ν_le Q.1.has.2, Q.1.mass_le]⟩ ⟨Q, z⟩

theorem corank_nonneg (f : X ⟶ Y) (y : s.Has Y) : 0 ≤ s.corank t f := h.ν_zero.ge.trans (h.le_corank y.all comp_zero)

theorem ν_le_zero (Q : s.Quot Y) (z : Q.q = 0) : s.ν t Q.M ≤ 0 := by simpa [s.σ.mass_eq_zero.2 (Q.isZero z)] using h.ν_le Q.has.2

theorem le_corank_of {f : X ⟶ Y} (x : s.Has X) (y : s.Has Y) (z : s.Has Z) (g : Y ⟶ Z) (o : f ≫ g = 0)
    (onto : ∀ {W} (q : Z ⟶ W), s.σ.above (-(7 / 4)) W → g ≫ q = 0 → q = 0) : s.ν t Z ≤ s.corank t f := by
  obtain ⟨Q, S, le, a, b⟩ := h.exists_pair y z g y.all ⟨.zero_id (isZero_zero D) Z, .zero, z⟩
  have c := h.ν_le_zero S (onto _ S.has.1.1 ((Category.id_comp _).symm.trans ((b _ S.has.1.1).1 S.tri.zero).2))
  linarith [h.le_corank Q ((a f x.1.2).2 ⟨comp_zero, by simpa⟩), show s.ν t y.all.M = 0 from h.ν_zero]

theorem isSylvester : IsSylvester fun M : Freyd s.prop.FullSubcategory => s.corank t M.rel.hom := by
  have sum {A B X : s.prop.FullSubcategory} (a : A ⟶ X) (b : B ⟶ X) {Z} (q : X.1 ⟶ Z) : (biprod.desc a b).hom ≫ q = 0 ↔ a.hom ≫ q = 0 ∧ b.hom ≫ q = 0 := by
    refine ⟨fun z => ⟨?_, ?_⟩, fun z => ?_⟩
    · rw [← biprod.inl_desc a b, ObjectProperty.FullSubcategory.comp_hom_assoc, z, comp_zero]
    · rw [← biprod.inr_desc a b, ObjectProperty.FullSubcategory.comp_hom_assoc, z, comp_zero]
    · rw [biprod.desc_eq]; exact (Preadditive.add_comp ..).trans (by simp [z])
  have mono {M M' : Freyd s.prop.FullSubcategory} (g : M ⟶ M') (_ : Epi g) : s.corank t M'.rel.hom ≤ s.corank t M.rel.hom := corank_le M'.G.2 fun S z => by
    obtain ⟨g, ⟨k, e⟩, rfl⟩ := Freyd.exists_homMk g
    obtain ⟨w, onto⟩ := Freyd.homMk_eq_zero.1 (zero_of_epi_comp _ (Freyd.homMk_cokernelProj g ⟨k, e⟩))
    replace e : k.hom ≫ M'.rel.hom = M.rel.hom ≫ g.hom := congr(($e).hom)
    exact h.le_corank_of M.R.2 M.G.2 S.has (g.hom ≫ S.q) (by simp [← reassoc_of% e, z]) fun q hi o => S.eq_zero hi <| by
      simpa [← ObjectProperty.FullSubcategory.comp_hom_assoc, onto] using w.hom ≫= (sum M'.rel g (S.q ≫ q)).2 ⟨by simp [reassoc_of% z], by simpa using o⟩
  have cok {M M' : Freyd s.prop.FullSubcategory} (g : M.G ⟶ M'.G) (k) :
      s.corank t (cokernel (Freyd.homMk g k)).rel.hom = s.corank t (biprod.desc M'.rel g).hom :=
    have e := (cokernelIsCokernel _).coconePointUniqueUpToIso (Freyd.isColimitCokernel g k)
    (mono e.inv inferInstance).antisymm (mono e.hom inferInstance)
  refine ⟨mono, fun {M} z => (h.corank_nonneg _ M.G.2).antisymm' (corank_le M.G.2 fun Q e => h.ν_le_zero Q ?_), fun {N M M'} f g => ?_⟩
  · obtain ⟨w, onto⟩ := Freyd.homMk_eq_zero.1 ((Freyd.id_def M).symm.trans (z.eq_of_src _ 0))
    simpa [← ObjectProperty.FullSubcategory.comp_hom_assoc, onto] using w.hom ≫= e
  obtain ⟨⟨f, _, rfl⟩, g, ⟨k, e⟩, rfl⟩ := And.intro (Freyd.exists_homMk f) (Freyd.exists_homMk g)
  rw [Freyd.homMk_comp, cok, cok]
  replace e : k.hom ≫ M'.rel.hom = M.rel.hom ≫ g.hom := congr(($e).hom)
  refine le_sub_iff_add_le.1 (corank_le M'.G.2 fun S z => le_sub_comm.1 (corank_le M.G.2 fun Q o => ?_))
  obtain ⟨Q', S', le, a, b⟩ := h.exists_pair M.G.2 M'.G.2 g.hom Q S
  replace b := (b _ S'.has.1.1).1 S'.tri.zero
  rw [sum] at o
  linarith [h.le_corank Q' ((a M.rel.hom M.R.2.1.2).2 ⟨o.1, by simp [← reassoc_of% e, z]⟩),
    h.le_corank S' ((sum M'.rel (f ≫ g) _).2 ⟨S.trans z b.1, (Category.assoc ..).trans (Q.trans o.2 b.2)⟩)]

theorem exists_heart [Linear ℚ D] : ∃ (V : Big.{max u v}) (Θ : s.prop.FullSubcategory ⥤ V.V), Θ.Additive ∧
    ∀ {X Y} (f : X ⟶ Y), len (cokernel (Θ.map f)) = s.corank t f.hom := by
  obtain ⟨V, H, k⟩ := h.isSylvester.exists_lift
  have := k.1
  refine ⟨V, Freyd.of _ ⋙ H, inferInstance, fun f => ?_⟩
  simp only [len_cokernel, Functor.comp_obj, Functor.comp_map, k.len, k.rank, sub_sub_cancel]
  exact h.isSylvester.coker (Freyd.isColimitπ ⟨f⟩)

end IsTest
end FormsAsCovers.Summit.Far.Lift.Class
