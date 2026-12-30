import Gln.GaussianModel.Cohomology.Complexes.Support.DerivedRestriction
import Gln.GaussianModel.Cohomology.Complexes.Support.Finite
import Gln.GaussianModel.Ramanujan.Stability.Heart

noncomputable section
namespace GaussianCohomology.Cut
open CategoryTheory Limits Function Filter Real RamanujanBound RamanujanBound.Variety Cx
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R]
  {P : Cx X R → Prop} {J : Ideal X.A} {E : Cx X R}

section
variable (ext : ∀ ⦃A B C⦄, IsExt A B C → isFin _ A → isFin _ C → P A → P C → P B)

variable (P J) in
def Holds : Prop := ∀ E : FiniteComplexes X R, J ≤ ann (𝟙 E.obj) → P E.obj

include ext

theorem Holds.of_thin {σ : Slicing (FiniteComplexes X R)} (r : Respects σ J) (h : ∀ θ E, σ.Between θ (θ + 1 / 10) E → J ≤ ann (𝟙 E.obj) → P E.obj) : Holds P J :=
  σ.thin_induction (by norm_num) h fun _ A _ B t a b z => ext (FinPart.isExt_iff.1 t.isExt) A.2 B.2 (a (r.lo t z)) (b (r.hi t z))

theorem Holds.of_push (f : Map Y X) [f.Linear] [Immersion f] (h : ∀ F, isFin _ F → P ((push R f).obj F)) : Holds P (idealOf f) := by
  obtain ⟨v, ex, r, p⟩ := ((polar X).eventually_standard.and ((eventually_respects (idealOf f)).and (eventually_push f))).exists
  obtain ⟨σ, s⟩ := ex R
  refine .of_thin ext (r s) fun θ E t z => ?_
  obtain ⟨F, ⟨e⟩⟩ := p s t z
  have o := isZero_zero (Cx Y R)
  exact ext ((IsExt.id_zero _ ((push R f).map_isZero o)).iso₂ ((isFin _).ι.mapIso e.symm)) ((FinPart.map (push R f)).obj F).2 (KeepsFin.fin (.of_isZero o)) (h _ F.2) (h _ (.of_isZero o))

theorem Holds.of_mul [X.Homog J] {s t : X.Form} (m : s.val * t.val ∈ J) (hs : Holds P (J ⊔ .span {s.val})) (ht : Holds P (J ⊔ .span {t.val})) : Holds P J := by
  obtain ⟨v, ex, g, r, rs, rt⟩ := ((polar X).eventually_standard.and ((eventually_gentle (-s.deg)).and ((eventually_respects J).and
    ((eventually_respects (J ⊔ .span {s.val})).and (eventually_respects (J ⊔ .span {t.val})))))).exists
  obtain ⟨σ, h⟩ := ex R
  refine .of_thin ext (r h) fun θ E thin z => ?_
  have := two_le_pi
  have b := (g h).below thin.below
  obtain ⟨C, c, T⟩ := IsTri.cone (ObjectProperty.homMk (mulFormInto s E.obj) : (FinPart.map (twist X R (-s.deg))).obj E ⟶ E)
  obtain ⟨I, p, i, e, -, Ti, _, Tp⟩ := Slicing.exists_image (θ := θ - 1) T b.mono thin.above.mono
  have bI := Tp.isExt.below₂ b (σ.below_lo (θ - 1) C).mono
  refine ext (FinPart.isExt_iff.1 Ti.isExt) I.2 (σ.hi _ C).2 (ht I ?_) (hs _ ?_)
  · refine (rt h).cancel_left Ti (u := 𝟙 I) bI (σ.above_hi (θ - 1) C) (le_trans ?_ (ann_le_left ..))
    refine (rt h).cancel_right Tp.inv.choose_spec ((σ.below_lo (θ - 1) C).shift (θ := θ - 1 + π) (-1)) thin.above ?_
    rw [show p.hom ≫ i.hom = mulFormInto s E.obj ≫ 𝟙 _ from (congrArg (·.hom) e).trans (Category.comp_id _).symm]
    exact sup_le (z.trans (ann_le_left ..)) ((Ideal.span_singleton_le_iff_mem _).2 (mem_ann.2 (kills_mul.1 (mem_ann.1 (z m)))))
  · refine (rs h).cancel_right Ti (u := 𝟙 _) bI (σ.above_hi (θ - 1) C) (le_trans ?_ (ann_le_right ..))
    exact sup_le (z.trans (ann_src_le _)) ((Ideal.span_singleton_le_iff_mem _).2 (mem_ann.2 (.right (kills_iff_mulFormInto.2 (FinPart.isTri_iff.1 T).zero) _)))

theorem Holds.of_points [j : X.Homog J] (h : ∀ x ∈ X.zeros J, Holds P x.ideal) (zero : ∀ E, IsZero E → P E) : Holds P J := by
  induction J using WellFoundedGT.induction generalizing j with | _ J ih
  by_cases i : X.irr ≤ J
  · exact fun E z => zero _ (isZero_of_supp (Set.subset_eq_empty (zeros_anti (i.trans z)) zeros_irr))
  by_cases! p : ∀ s t : X.Form, s.val * t.val ∈ J → s.val ∈ J ∨ t.val ∈ J
  · have := isPrime_of_forms (I := J) (fun e => i (e ▸ le_top)) p
    exact h ⟨J, i⟩ (le_refl J)
  obtain ⟨s, t, m, a, b⟩ := p
  have up (s : X.Form) (n : s.val ∉ J) := ih (J ⊔ .span {s.val}) (left_lt_sup.2 (by simpa using n)) fun x z => h x (zeros_anti le_sup_left z)
  exact .of_mul ext m (up s a) (up t b)

end

theorem cover_induction {ι : Type*} {Y : ι → Variety k} [∀ i, (Y i).Projective] (f : ∀ i, Map (Y i) X) [∀ i, (f i).Linear] [∀ i, Immersion (f i)]
    (zero : ∀ E, IsZero E → P E) (ext : ∀ ⦃A B C⦄, IsExt A B C → isFin _ A → isFin _ C → P A → P C → P B) (h : ∀ i F, isFin _ F → P ((push R (f i)).obj F))
    (fin : isFin _ E) (s : E.supp ⊆ ⋃ i, X.zeros (idealOf (f i))) : P E :=
  Holds.of_points ext (J := ann (𝟙 E)) (fun _ m F z => have ⟨i, l⟩ := Set.mem_iUnion.1 (s m); Holds.of_push ext (f i) (h i) F (le_trans l z)) zero ⟨E, fin⟩ le_rfl

theorem exists_cl_eq_sum {ι : Type} [Fintype ι] {Y : ι → Variety k} [∀ i, (Y i).Projective] (f : ∀ i, Map (Y i) X) [∀ i, (f i).Linear] [∀ i, Immersion (f i)]
    (fin : isFin _ E) (s : E.supp ⊆ ⋃ i, X.zeros (idealOf (f i))) : ∃ y : ∀ i, ClassSpace (Y i) R, E.cl = ∑ i, ClassSpace.push (f i) (y i) := by
  classical
  refine cover_induction (P := fun E => ∃ y : ∀ i, ClassSpace (Y i) R, E.cl = ∑ i, ClassSpace.push (f i) (y i)) f (fun _ z => ⟨0, by simp [cl_of_isZero z]⟩)
    (fun _ _ _ t a c ⟨y, e⟩ ⟨z, e'⟩ => ⟨y + z, by simp [t.cl a c, e, e', Finset.sum_add_distrib]⟩) (fun i F h => ⟨Pi.single i F.cl, ?_⟩) fin s
  rw [cl_push _ h, Fintype.sum_eq_single i (by simp +contextual), Pi.single_eq_same]

omit [X.Projective] [Y.Projective] [Norm R] [Neumann R] in
theorem supp_push_subset (f : Map Y X) [f.Linear] (M : Y.Rep R) : X.supp (M.push f) ⊆ X.zeros (idealOf f) :=
  supp_subset_zeros <| le_of_forms fun s h => Module.mem_annihilator.2 <| (f.push M.toMod).induction (fun _ m d =>
    f.push_eq ((f.push M.toMod).smul_mem s.mem d) (zero_mem _) (by rw [map_smulₛₗ, (mem_idealOf f s).1 h, zero_smul, map_zero])) (by simp +contextual)

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {μ : ClassSpace X R →L[ℝ] B}

theorem apply_push_eq_zero (f : Map Y X) [f.Linear] [f.Affine] (h : ∀ M : X.Rep R, X.supp M ⊆ X.zeros (idealOf f) → μ M.cl = 0) (y) : μ (ClassSpace.push f y) = 0 :=
  congr($(ClassSpace.ext_sheaf (S := μ ∘L ClassSpace.push f) (T := 0) fun M s => (congrArg μ (ClassSpace.push_cl_of_le f Map.Affine.out s)).trans (h _ (supp_push_subset f M))) y)

theorem apply_cl_eq_zero (fin : isFin _ E) (h : ∀ M : X.Rep R, X.supp M ⊆ E.supp → μ M.cl = 0) : μ E.cl = 0 := by
  obtain ⟨y, e⟩ := exists_cl_eq_sum (fun _ : Unit => X.cutMap (ann (𝟙 E))) fin (by simp [Derived.supp, Set.iUnion_const])
  rw [e, Fintype.sum_unique, apply_push_eq_zero _ (by rwa [idealOf_cutMap])]

end GaussianCohomology.Cut
