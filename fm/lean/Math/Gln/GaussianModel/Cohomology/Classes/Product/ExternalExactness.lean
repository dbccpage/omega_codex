import Gln.GaussianModel.Cohomology.Classes.Product.ExternalProductCriterion

noncomputable section
namespace GaussianCohomology
open RamanujanBound Variety Rep Function CategoryTheory Finset

variable {k : Type} [Field k] {X Y : Variety k} {R S N : Type} [Ring R] [Algebra k R] [Ring S] [Algebra k S] [Ring N] [Algebra k N]
  (P : Pairing k R S N) {E E' E'' : X.Rep R} {F F' F'' : Y.Rep S} {g h : X.G} {g' h' : Y.G}

namespace Pairing

theorem like_of_maps (T : X.Rep R → Y.Rep S) (h : ∀ (E E' : X.Rep R) (u : E ⟶ E'), X.IsoOn .univ u.hom → (T E).Like (T E')) (e : E.Like E') :
    (T E).Like (T E') :=
  (e.congr (fun G => (T E).Like (T G)) fun _ _ u i => propext ⟨(·.trans (h _ _ u i)), (·.trans (h _ _ u i).symm)⟩).mp (.refl _)

theorem product_congr {F F' : X.Rep S} (e : E.Like E') (e' : F.Like F') : (P.product E F).Like (P.product E' F') :=
  ((like_of_maps (·.outer F) (fun _ _ u i => like_of_isoOn (outerMap u (𝟙 F)) (i.rTensor (Q := F))) e).trans
    (like_of_maps E'.outer (fun _ _ u i => like_of_isoOn (outerMap (𝟙 E') u) (i.lTensor (Q := E'))) e')).map _

theorem box_congr (e : E.Like E') (e' : F.Like F') : (P.box E F).Like (P.box E' F') := P.product_congr (e.pull _) (e'.pull _)

theorem like_box_twist (E : X.Rep R) (F : Y.Rep S) (g : X.G) (h : Y.G) : (P.box (E.twist g) (F.twist h)).Like ((P.box E F).twist (g, h)) :=
  let ⟨_, B⟩ := P.exists_boxes E F; (B.twist g h).like_box

theorem exists_boxEquiv (E : X.Rep R) (F : Y.Rep S) : ∃ e : P.Tensor E F ≃ₗ[N] P.box E F, P.Boxes E F (P.box E F) fun m n => e (P.tmul m n) := by
  obtain ⟨b, B⟩ := P.exists_boxes E F
  obtain ⟨g, e⟩ := P.isTensor.lift _ b B.tensor.1
  obtain rfl := funext₂ e
  exact ⟨.ofBijective g (P.isTensor.bijective B.tensor g e), B⟩

theorem short_box (u : E ⟶ E') (v : F ⟶ F') (u' : E' ⟶ E'') (v' : F' ⟶ F'') (i : Injective (P.tensorMap₂ u.lin v.lin))
    (x : Exact (P.tensorMap₂ u.lin v.lin) (P.tensorMap₂ u'.lin v'.lin)) (s : Surjective (P.tensorMap₂ u'.lin v'.lin)) : (P.box E F).Short (P.box E' F') (P.box E'' F'') := by
  obtain ⟨e, B⟩ := P.exists_boxEquiv E F
  obtain ⟨e', B'⟩ := P.exists_boxEquiv E' F'
  obtain ⟨e'', B''⟩ := P.exists_boxEquiv E'' F''
  obtain ⟨w, a⟩ := B.exists_hom B' u v
  obtain ⟨w', b⟩ := B'.exists_hom B'' u' v'
  have a : w.lin ∘ₗ e.toLinearMap = e'.toLinearMap ∘ₗ P.tensorMap₂ u.lin v.lin := Pairing.hom_ext (by simpa using a)
  have b : w'.lin ∘ₗ e'.toLinearMap = e''.toLinearMap ∘ₗ P.tensorMap₂ u'.lin v'.lin := Pairing.hom_ext (by simpa using b)
  have i : Function.Injective (w.lin ∘ₗ e.toLinearMap) := a ▸ e'.injective.comp i
  have s : Surjective (w'.lin ∘ₗ e'.toLinearMap) := b ▸ e''.surjective.comp s
  have x := Exact.of_ladder_linearEquiv_of_exact a b x
  exact .of_exact w w' (.of_comp_right (g := e) i e.surjective) x (.of_comp (g := e') s)

variable [RegularRing R] [RegularRing S] in
theorem short_box_left (s : E.Short E' E'') (F : Y.Rep S) : (P.box E F).Short (P.box E' F) (P.box E'' F) :=
  let ⟨_, _, _, u, v, s, a, b, c⟩ := s
  (P.short_box u (𝟙 F) v (𝟙 F) (P.tensorMap_injective s.inj injective_id) (P.exact_left F (f := u.lin) (g := v.lin) s.exact)
    (P.tensorMap_surjective s.surj surjective_id)).congr (P.box_congr a.symm (.refl _)) (P.box_congr b.symm (.refl _)) (P.box_congr c.symm (.refl _))

variable [RegularRing R] [RegularRing S] in
theorem short_box_right (E : X.Rep R) (s : F.Short F' F'') : (P.box E F).Short (P.box E F') (P.box E F'') :=
  let ⟨_, _, _, u, v, s, a, b, c⟩ := s
  (P.short_box (𝟙 E) u (𝟙 E) v (P.tensorMap_injective injective_id s.inj) (P.exact_right E (f := u.lin) (g := v.lin) s.exact)
    (P.tensorMap_surjective surjective_id s.surj)).congr (P.box_congr (.refl _) a.symm) (P.box_congr (.refl _) b.symm) (P.box_congr (.refl _) c.symm)

section
variable (p : X.Polarises h) (q : X.Generated h) (p' : Y.Polarises h') (q' : Y.Generated h') (r : E.RegularFrom h g) (r' : F.RegularFrom h' g')
include p q p' q' r r'

theorem regular_box : (P.box (E.H 0) (F.H 0)).Regular (h, h') (g, g') :=
  let ⟨_, B⟩ := exists_boxes_outer (E.H 0) (F.H 0)
  (isMap _ P.both).regular (p.prod p') (q.prod q') (fun n => (Mod.isBox ..).good (r n).good (r' n).good) fun n =>
    have := (r n).finite; have := (r n).projective; have := (r' n).finite; have := (r' n).projective
    (B.part (g + n • h) (g' + n • h')).projective

theorem regularFrom_box : (P.box E F).RegularFrom (h, h') (g, g') := fun n =>
  let ⟨_, B⟩ := P.exists_boxes (E.H 0) (F.H 0)
  have := (r n).finite; have := (r n).projective; have := (r' n).finite; have := (r' n).projective
  have t := B.part (g + n • h) (g' + n • h')
  (P.box_congr E.like_H F.like_H).symm.fine (.of_good (P.regular_box p q p' q' r r' n) t.finite t.projective)

theorem dimH_box [Norm R] [Neumann R] [Norm S] [Neumann S] [Norm N] [Neumann N] : (P.box E F).dimH 0 (g, g') = E.dimH 0 g * F.dimH 0 g' :=
  let ⟨_, B⟩ := P.exists_boxes (E.H 0) (F.H 0)
  (congrFun₂ (P.box_congr E.like_H F.like_H).dimH ..).trans ((dimH_of_good (P.regular_box p q p' q' r r').good).trans (B.part g g').realModuleDim_eq_mul)

end
end Pairing

namespace ClassSpace
variable [X.Projective] [Y.Projective] [Norm R] [Neumann R] [Norm S] [Neumann S] [Norm N] [Neumann N]

omit [Norm N] [Neumann N] in
theorem isSheaf_box (a : E.IsSheaf) (b : F.IsSheaf) : (P.box E F).IsSheaf :=
  let ⟨_, r⟩ := (a.eventually X.ample_pol 0).exists; let ⟨_, r'⟩ := (b.eventually Y.ample_pol 0).exists
  (P.regularFrom_box X.polarises_pol X.generated_pol Y.polarises_pol Y.generated_pol r r').isSheaf (X.ample_pol.prod Y.ample_pol)

variable (Y) in
theorem exists_norm_cl_box_le (g : X.G) : ∃ C ≥ (0 : ℝ), ∀ (R S N : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] [Ring S] [Algebra k S] [Norm S]
    [Neumann S] [Ring N] [Algebra k N] [Norm N] [Neumann N] (P : Pairing k R S N) (E : X.Rep R), E.RegularFrom X.pol g →
      ∀ F : Y.Rep S, F.Standard → ‖(P.box E F).cl‖ ≤ C * E.size * F.size := by
  obtain ⟨A, A0, hA⟩ := exists_norm_cl_le (X.ample_pol.prod Y.ample_pol) (g, 0)
  obtain ⟨m, B, B0, hB⟩ := exists_size_le (X.ample_pol.prod Y.ample_pol) (g, 0)
  choose C C0 hC using exists_total_le (X := X)
  choose D D0 hD using exists_total_le (X := Y)
  refine ⟨A * (B * ∑ n ∈ range m, C (g + n • X.pol) * D (0 + n • Y.pol)), mul_nonneg A0 (mul_nonneg B0 (sum_nonneg fun _ _ => mul_nonneg (C0 _) (D0 _))), ?_⟩
  intro R S N _ _ _ _ _ _ _ _ _ _ _ _ P E r F r'
  have t := P.regularFrom_box X.polarises_pol X.generated_pol Y.polarises_pol Y.generated_pol r r'
  grw [hA N _ t, hB N _ (t.isSheaf (X.ample_pol.prod Y.ample_pol))]
  simp only [mul_assoc, sum_mul]
  gcongr with n
  have e := (t n).total.trans (P.dimH_box X.polarises_pol X.generated_pol Y.polarises_pol Y.generated_pol (r.add n) (r'.add n))
  refine e.trans_le ((mul_le_mul ((E.dimH_le_total ..).trans (hC _ R E (r.isSheaf X.ample_pol)))
    ((F.dimH_le_total ..).trans (hD _ S F (r'.isSheaf Y.ample_pol))) realModuleDim_nonneg (mul_nonneg (C0 _) E.size_nonneg)).trans_eq (by ring))

variable (X Y) in
theorem box_spec : ∃ C ≥ (0 : ℝ), ∀ (R S N : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] [Ring S] [Algebra k S] [Norm S] [Neumann S]
    [Ring N] [Algebra k N] [Norm N] [Neumann N] (P : Pairing k R S N), (∀ (x : ClassSpace X R) (y : ClassSpace Y S), ‖box P x y‖ ≤ C * ‖x‖ * ‖y‖) ∧
      ∀ (E : X.Rep R) (F : Y.Rep S), E.IsSheaf → F.IsSheaf → box P E.cl F.cl = (P.box E F).cl := by
  obtain ⟨C, C0, hC⟩ := exists_norm_cl_box_le Y (0 : X.G)
  refine ⟨C, C0, fun R S N _ _ _ _ _ _ _ _ _ _ _ _ P => ?_⟩
  have add {E : X.Rep R} (s : E.IsSheaf) : Rep.Additive fun F : Y.Rep S => (P.box E F).cl := fun _ _ _ e a _ c =>
    (P.short_box_right E e).cl (isSheaf_box P s a) (isSheaf_box P s c)
  have ex (E : X.Rep R) (s : E.IsSheaf) : ∃ T : ClassSpace Y S →L[ℝ] ClassSpace (X.prod Y) N, ∀ F : Y.Rep S, F.IsSheaf → T F.cl = (P.box E F).cl := by
    obtain ⟨n, r⟩ := (s.eventually X.ample_pol 0).exists
    obtain ⟨D, D0, hD⟩ := exists_norm_cl_box_le Y (0 + n • X.pol)
    exact (exists_lift (add s) (mul_nonneg D0 E.size_nonneg) (hD R S N P E r)).imp fun _ => And.right
  choose! μ hμ using ex
  obtain ⟨T, le, e⟩ := exists_lift (μ := μ) (fun _ _ _ e a b c => ext_sheaf fun F s => by
    simpa [hμ, a, b, c, s] using (P.short_box_left e F).cl (isSheaf_box P a s) (isSheaf_box P c s)) C0 fun E r => by
    have s := r.isSheaf X.ample_pol
    obtain ⟨T, le, e⟩ := exists_lift (add s) (mul_nonneg C0 E.size_nonneg) (hC R S N P E r)
    obtain rfl : μ E = T := ext_sheaf fun F t => by rw [e F t, hμ E s F t]
    exact (μ E).opNorm_le_bound (mul_nonneg C0 E.size_nonneg) le
  have a (E : X.Rep R) (F : Y.Rep S) (s : E.IsSheaf) (t : F.IsSheaf) : T E.cl F.cl = (P.box E F).cl := by rw [e E s, hμ E s F t]
  have b : ∀ (E : X.Rep R) (F : Y.Rep S), E.IsSheaf → F.IsSheaf → box P E.cl F.cl = (P.box E F).cl := by
    unfold box
    exact Classical.epsilon_spec (p := fun T : ClassSpace X R →L[ℝ] ClassSpace Y S →L[ℝ] ClassSpace (X.prod Y) N =>
      ∀ (E : X.Rep R) (F : Y.Rep S), E.IsSheaf → F.IsSheaf → T E.cl F.cl = (P.box E F).cl) ⟨T, a⟩
  obtain rfl : box P = T := ext_sheaf fun E s => ext_sheaf fun F t => by rw [a E F s t, b E F s t]
  exact ⟨fun x => ContinuousLinearMap.le_of_opNorm_le _ (le x), b⟩

theorem box_cl (a : E.IsSheaf) (b : F.IsSheaf) : box P E.cl F.cl = (P.box E F).cl := let ⟨_, _, h⟩ := box_spec X Y; (h R S N P).2 E F a b

variable {P} in
theorem _root_.GaussianCohomology.Pairing.Boxes.cl {G b} (h : P.Boxes E F G b) (s : E.IsSheaf) (t : F.IsSheaf) : ClassSpace.box P E.cl F.cl = G.cl :=
  (box_cl P s t).trans h.like_box.cl

variable (X Y) in
theorem exists_norm_box_le : ∃ C ≥ (0 : ℝ), ∀ (R S N : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] [Ring S] [Algebra k S] [Norm S] [Neumann S]
    [Ring N] [Algebra k N] [Norm N] [Neumann N] (P : Pairing k R S N) (x : ClassSpace X R) (y : ClassSpace Y S), ‖box P x y‖ ≤ C * ‖x‖ * ‖y‖ :=
  let ⟨C, C0, h⟩ := box_spec X Y; ⟨C, C0, fun R S N _ _ _ _ _ _ _ _ _ _ _ _ P => (h R S N P).1⟩

end ClassSpace
end GaussianCohomology
