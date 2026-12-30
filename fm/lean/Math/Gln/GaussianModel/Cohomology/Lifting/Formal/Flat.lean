import Gln.GaussianModel.Cohomology.Lifting.Formal.Exact
import Gln.GaussianModel.Cohomology.Lifting.Formal.Cokernel
import Gln.GaussianModel.Cohomology.Classes.Product.Main

noncomputable section
namespace GaussianCohomology.Lift
open RamanujanBound Variety TensorProduct Function CategoryTheory Filter ClassSpace
variable {k R S N ι : Type} [Field k] [Ring R] [Algebra k R] [Norm R] [Neumann R] [Ring S] [Algebra k S] [Norm S] [Neumann S] [Ring N] [Algebra k N] [Norm N] [Neumann N]
  [Fintype ι] {X V : Variety k} [X.Projective] [V.Projective] (Q : Pairing k S R N) {n : ℕ → ℕ} (g : ℕ → X.G)
  (d : ∀ j, Matrix (Fin (n (j + 1))) (Fin (n j)) (X.A ⊗[k] S)) (ν : ℕ → ClassSpace X R →L[ℝ] ℝ)

structure Coranks : Prop where
  mem (j i i') : d j i i' ∈ X.O.timesDeg S (g j - g (j + 1))
  mul (j) : d (j + 1) * d j = 0
  sum (j x) : ν j x + ν (j + 1) x = n j * chi (twist (g j) x)
  rdim (j) : ∃ h b, X.Ample h ∧ ∀ E : X.Rep R, E.RegularFrom h b → rdim N (SectionsCokernel Q (E.H 0) (g (j + 1)) (g j) (d j)) = ν j E.cl

theorem presents_frees [DecidableEq ι] (a : X.G) : Presents (frees X S ι a) (fun i => (Pi.single i 1 : ι → X.A ⊗[k] S)) (.free S ι X a) :=
  ⟨basis_mem a, nofun, fun r => ⟨r, ev_basis r⟩, fun r z => (ev_basis r).symm.trans z ▸ zero_mem _⟩

theorem like_frees (f : Map V X) [f.Linear] (a : X.G) (m : ℕ) {E : V.Rep R} (s : E.IsSheaf) :
    letI L := Q.product ((frees X S (Fin m) a).pull f) E
    L.IsSheaf ∧ (∀ b, E.Fine (b + f.deg a) → L.Fine b) ∧ ∀ b, chi (twist b L.cl) = m * chi (twist (f.deg a + b) E.cl) := by
  obtain ⟨_, p, l, -⟩ := exists_pres s
  obtain ⟨_, h⟩ := ((presents_frees (ι := Fin m) a).pull f).product p.presents Q
  rw [show ((Pres.free S (Fin m) X a).map (.of f (.id k S))).along Q.left = .free N _ V (f.deg a) from Pres.ext rfl (by simp)] at h
  have e := ((p.presents.map Q.right).pi _).like h |>.trans (Q.product_congr (.refl _) l)
  replace s := l.symm.isSheaf s
  refine ⟨e.isSheaf (.pi fun _ => (s.map _).twist _), fun b r => e.fine (.pi fun _ => Rep.fine_twist.2 ((l.symm.fine r).map _)), fun b => ?_⟩
  rw [← e.cl, cl_pi fun _ => (s.map _).twist _, ← twist_cl, ← map_cl _ s, l.cl]
  simp only [← map_twist, map_sum, chi_map, twist_twist]; simp [add_comm]

theorem bijective_part {E F : V.Rep R} (u : E ⟶ F) (g) : Bijective (u.part g) ↔ Set.BijOn u.mod.hom (E.deg g) (F.deg g) :=
  ⟨fun b => ⟨fun _ => u.mod.map_mem, fun x m y n e => congrArg Rep.Part.val (@b.1 ⟨x, m⟩ ⟨y, n⟩ (Rep.Part.ext e)), fun y m => let ⟨x, e⟩ := b.2 ⟨y, m⟩; ⟨x.1, x.2, congrArg Rep.Part.val e⟩⟩,
    fun b => ⟨fun x y e => Rep.Part.ext (b.injOn x.2 y.2 (congrArg Rep.Part.val e)), fun y => let ⟨x, m, e⟩ := b.surjOn y.2; ⟨⟨x, m⟩, Rep.Part.ext e⟩⟩⟩

theorem Presents.eventually_twist {E : V.Rep R} {x : ι → E} {p} (h : Presents E x p) (s : E.IsSheaf) (b a : V.G) :
    ∀ᶠ m : ℕ in atTop, Bijective ((E.twist (a + m • V.pol)).toH.part b) := by
  filter_upwards [h.eventually_good s (b + a)] with m ⟨e, _⟩
  rw [add_assoc, bijective_part] at e
  rw [bijective_part, show ((E.twist (a + m • V.pol)).H 0).deg b = _ from Mod.cohomologyDegreePart_twist ..]; exact e

namespace Coranks
variable {Q g d ν} (c : Coranks Q g d ν) (f : Map V X) [f.Linear] {E : V.Rep R} {x : ι → E} {p : Pres V R ι}

abbrev pres (j : ℕ) : Pres X S (Fin (n j)) := .ofRows (g j) (d j) (c.mem j)

abbrev times (j : ℕ) (E : V.Rep R) : V.Rep N := Q.product ((c.pres j).rep.pull f) E

theorem exists_maps (j) : ∃ u : (c.pres (j + 1)).rep ⟶ frees X S (Fin (n j)) (g j), Exact u.mod.hom (evHom (c.pres j).presents.mem).mod.hom := by
  obtain ⟨u, e⟩ := (c.pres (j + 1)).presents.exists_hom (F := frees X S (Fin (n j)) (g j)) (y := d j) (fun i => mem_frees.2 (neg_add_eq_sub _ (g j) ▸ c.mem j i))
    (Set.forall_mem_range.2 fun i => (ev_frees ..).trans (funext fun i' => (Finset.sum_apply ..).trans congr($(c.mul j) i i')))
  refine ⟨u, fun r => (Iff.intro ((c.pres j).presents.ker r) (c.pres j).presents.holds.span).trans ((Submodule.mem_span_range_iff_exists_fun _).trans ?_)⟩
  exact ((c.pres (j + 1)).presents.onto.exists.trans (exists_congr fun z => ((e z).trans (ev_frees ..)).congr_left)).symm

theorem rightExact (j) : RightExact (c.pres (j + 1)).rep (frees X S (Fin (n j)) (g j)) (c.pres j).rep :=
  let ⟨u, e⟩ := c.exists_maps j; ⟨u, _, e, (c.pres j).presents.onto⟩

theorem eventually_realDim_times_part (h : Presents E x p) (s : E.IsSheaf) (j a) : ∀ᶠ m : ℕ in atTop, Rep.Space N ((c.times f j E).Part (a + m • V.pol)) ∧
    GaussianCohomology.rdim N ((c.times f j E).Part (a + m • V.pol)) = ν j (push f (twist (a + m • V.pol) E.cl)) := by
  obtain ⟨e, b, amp, dim⟩ := c.rdim j
  obtain ⟨l, reg⟩ := (Rep.eventually_regularFrom X.ample_pol X.ample_pol (.inr amp) 0 b).exists
  have far (b : X.G) : ∀ᶠ m : ℕ in atTop, (E.twist (a + m • V.pol)).RegularFrom (f.deg X.pol) (f.deg b) :=
    let ⟨_, _, amp, r⟩ := s
    (Rep.eventually_regularFrom amp V.ample_pol (.inl (X.generated_pol.comap f)) _ (f.deg b + a)).mono fun m h => Rep.regularFrom_twist.2 (add_assoc _ a _ ▸ h R E r)
  filter_upwards [far (-(l • X.pol)), far (g j), far (g (j + 1)), h.eventually_twist s (f.deg (g j)) a, h.eventually_twist s (f.deg (g (j + 1))) a] with m r r₁ r₂ b₁ b₂
  generalize a + m • V.pol = a at *
  let F := ((E.twist a).H 0).push f
  let u : (E.twist a).push f ⟶ F.H 0 := Rep.pushMap (E.twist a).toH f ≫ F.toH
  have bij {g} (r : (E.twist a).RegularFrom (f.deg X.pol) (f.deg g)) (b : Bijective ((E.twist a).toH.part (f.deg g))) : Bijective (u.part g) := by
    refine Bijective.comp (g := F.toH.part g) (f := (Rep.pushMap (E.twist a).toH f).part g)
      (Rep.bijective_toCohomology_part (by simpa using (r.push f X.polarises_pol X.generated_pol).1 0)) ((((E.twist a).H 0).pushPart f g).bijective.of_comp_iff' _ |>.1 ?_)
    convert b.comp ((E.twist a).pushPart f g).bijective using 1
    exact funext fun _ => Rep.Part.ext (f.fromPush_pushMap ..)
  obtain ⟨v⟩ := nonempty_projection Q f (c.pres j).rep E a
  obtain ⟨w⟩ := nonempty_product_part_equiv_cokernel Q (c.pres j).presents (sub_add_cancel ..) u (bij r₁ b₁) (bij r₂ b₂).2
  have fr : F.RegularFrom _ _ := (r.push f X.polarises_pol X.generated_pol).2
  have := (fr.isSheaf X.ample_pol).finite 0
  have := (fr.isSheaf X.ample_pol).projective 0
  have : Module.Projective N (Fin (n j) → Sections.Up Q (F.H 0) (g j)) := .of_equiv DFinsupp.linearEquivFunOnFintype
  refine ⟨⟨.equiv (w.symm ≪≫ₗ v), .of_equiv (w.symm ≪≫ₗ v)⟩, ?_⟩
  rw [realModuleDim_congr (v.symm ≪≫ₗ w), twist_cl, push_cl f (s.twist a) X.polarises_pol r]
  exact dim F (by simpa using reg R (F.twist (-(l • X.pol))) (by simpa using fr))

theorem short_times (s : E.IsSheaf) (j) : (c.times f (j + 1) E).Short (Q.product ((frees X S (Fin (n j)) (g j)).pull f) E) (c.times f j E) := by
  obtain ⟨_, p, l, -⟩ := exists_pres s
  have free := like_frees Q f (g j) (n j) (l.symm.isSheaf s)
  obtain ⟨_, h⟩ := ((presents_frees (ι := Fin (n j)) (g j)).pull f).product p.presents Q
  refine .congr ((((c.rightExact j).pull f).left Q p.rep).short (a := 0) ?_) (Q.product_congr (.refl _) l) (Q.product_congr (.refl _) l) (Q.product_congr (.refl _) l)
  filter_upwards [c.eventually_realDim_times_part f p.presents (l.symm.isSheaf s) j 0, c.eventually_realDim_times_part f p.presents (l.symm.isSheaf s) (j + 1) 0,
    h.eventually_good free.1 0] with m a b e
  refine ⟨b.1, h.finite _, ?_⟩
  generalize 0 + m • V.pol = m at *
  rw [a.2, b.2, e.2, add_comm, c.sum, ← push_twist, chi_push, free.2.2, twist_twist]

theorem isSheaf_times (s : E.IsSheaf) (j) : (c.times f j E).IsSheaf :=
  Rep.isSheaf_of_resolution (K := (c.times f · E)) (c.short_times f s) (fun _ => (like_frees Q f _ _ s).1) j

theorem chi_times (s : E.IsSheaf) (j a) : chi (twist a (c.times f j E).cl) = ν j (push f (twist a E.cl)) := by
  obtain ⟨_, p, l, -⟩ := exists_pres s
  obtain ⟨_, h⟩ := ((c.pres j).presents.pull f).product p.presents Q
  rw [← l.cl, times, ← (Q.product_congr (.refl _) l).cl]
  refine eq_of_ray (g := V.pol) (h := V.pol) chi (ν j ∘L push f) ?_
  filter_upwards [c.eventually_realDim_times_part f p.presents (l.symm.isSheaf s) j a, h.eventually_good (c.isSheaf_times f (l.symm.isSheaf s) j) a] with m x y
  rw [twist_twist, twist_twist, add_comm]; exact y.2.symm.trans x.2

theorem exists_operator (j) : ∃ T : ClassSpace V R →L[ℝ] ClassSpace V N, (∀ E : V.Rep R, E.IsSheaf → T E.cl = (c.times f j E).cl) ∧ ∀ a x, chi (twist a (T x)) = ν j (push f (twist a x)) := by
  obtain ⟨m, reg⟩ := ((eventually_all_finset (.range V.width)).2 fun i _ => Rep.eventually_regularFrom V.ample_pol V.ample_pol (.inr V.ample_pol) 0 (f.deg (g (j + i)))).exists
  obtain ⟨a, C, _, le⟩ := exists_norm_le_chi N V (m • V.pol)
  obtain ⟨T, -, e⟩ := ClassSpace.exists_lift (μ := fun E => (c.times f j E).cl) (.of (fun _ _ l s => ⟨l.isSheaf s, (Q.product_congr (.refl _) l).cl⟩) fun _ _ _ u v h x y z =>
    (RightExact.right Q _ ⟨u, v, h.2, h.3⟩).cl (c.isSheaf_times f x j) (c.isSheaf_times f y j) (c.isSheaf_times f z j) fun _ => by
      rw [c.chi_times f x, c.chi_times f y, c.chi_times f z, (Rep.Short.of_exact u v h.1 h.2 h.3).cl x z]; simp only [map_add])
    (C := C * ‖ν j ∘L push f ∘L twist a‖) (by positivity) fun E r => by
      have s := r.isSheaf V.ample_pol
      refine (le _ fun l => Rep.fine_of_resolution (K := fun i => c.times f (j + i) E) (fun i => c.short_times f s (j + i)) (fun _ => (like_frees Q f _ _ s).1)
        fun i lt => (like_frees Q f _ _ s).2.1 _ (add_rotate _ (m • V.pol) _ ▸ reg i (by simpa) R E r l)).trans ?_
      rw [c.chi_times f s, mul_assoc]; gcongr
      exact (le_abs_self _).trans ((ν j ∘L push f ∘L twist a).le_opNorm_of_le (norm_cl_le r))
  exact ⟨T, e, fun a x => congr($(ext_sheaf (S := chi ∘L twist a ∘L T) (T := ν j ∘L push f ∘L twist a) fun E s => congr(chi (twist a $(e E s))).trans (c.chi_times f s j a)) x)⟩

theorem eventually_self (j a) : ∀ᶠ m : ℕ in atTop, GaussianCohomology.rdim S ((c.pres j).rep.Part (a + m • X.pol)) = ν j (twist (a + m • X.pol) 1) := by
  obtain ⟨_, h⟩ := ((c.pres j).presents.pull (.id X)).product (presents_frees (ι := Unit) 0) Q
  rw [Pres.along, Pres.map_map] at h
  obtain ⟨u, b⟩ := (h.congr (q := (c.pres j).along Q.left) (.prodPUnit _) (add_zero _).symm fun _ _ =>
    Pres.holds_box.trans ⟨(·.1 ()), fun h => ⟨fun _ => h, by simp [Pres.Holds]⟩⟩).exists_bijective ((c.pres j).presents.map Q.left)
  filter_upwards [c.eventually_realDim_times_part (.id X) (presents_frees (ι := Unit) 0) (isSheaf_frees ..) j a] with m e
  rw [← ((Rep.isMap _ Q.left).induced _).realModuleDim_eq_of_isInduced, ← realModuleDim_congr (.ofBijective (u.part _) ⟨Rep.part_injective b.1 _, Rep.part_surjective b.2 _⟩), e.2, cl_frees]; simp

theorem short (j) : (c.pres (j + 1)).rep.Short (frees X S (Fin (n j)) (g j)) (c.pres j).rep := by
  have good j := (presents_frees (ι := Fin (n j)) (S := S) (g j)).eventually_good (isSheaf_frees ..) 0
  refine (c.rightExact j).short (a := 0) ?_
  filter_upwards [c.eventually_self j 0, c.eventually_self (j + 1) 0, good j, good (j + 1)] with m a b e e'
  generalize 0 + m • X.pol = m at *
  refine ⟨⟨(c.pres _).presents.finite _, ?_⟩, (presents_frees _).finite _, by rw [a, b, e.2, add_comm, c.sum, cl_frees, ← chi_map Q.left, ← chi_map Q.right]; simp [-chi_map, add_comm]⟩
  obtain ⟨u, v, ex, s⟩ := c.rightExact (j + 1)
  have := (c.pres (j + 1 + 1)).presents.finite m
  have := (presents_frees (ι := Fin (n (j + 1))) (S := S) (g (j + 1))).finite m
  have := (isSheaf_frees X S (Fin (n (j + 1))) (g (j + 1))).projective 0 m
  have := Module.Projective.of_equiv (LinearEquiv.ofBijective _ e'.1).symm
  exact .of_equiv ((Rep.part_exact ex m).linearEquivOfSurjective (Rep.part_surjective s m))

theorem isSheaf (j) : (c.pres j).rep.IsSheaf := Rep.isSheaf_of_resolution (K := (c.pres · |>.rep)) c.short (fun _ => isSheaf_frees ..) j

theorem chi_self (j a) : chi (twist a (c.pres j).rep.cl) = ν j (twist a 1) := eq_of_ray (g := X.pol) (h := X.pol) _ _ <| by
  filter_upwards [c.eventually_self j a, (c.pres j).presents.eventually_good (c.isSheaf j) a] with m x y
  rw [twist_twist, twist_twist, add_comm]; exact y.2.symm.trans x

end Coranks
end GaussianCohomology.Lift
