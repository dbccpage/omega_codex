import Gln.GaussianModel.ArthurParameters.Tower.Matching.FormalSections
import Gln.GaussianModel.ArthurParameters.Tower.Matching.SplittingTransfer
import Gln.GaussianModel.Ramanujan.Averaging.CornerPoleBound
import Gln.GaussianModel.Ramanujan.Averaging.FaceClosure

namespace ArthurParameters.Tower.Match

open RamanujanBound CategoryTheory Limits Variety Average GrMod Spectator

noncomputable section

variable {k K S : Type} [Field k] [Field K] [Algebra k K] [Ring S] {P X : Variety k}

namespace HasSection

variable {C : Type} [SmallCategory C] [Abelian C] {M N : X.Sheaf C} {U : C ⥤ ModuleCat.{0} S} [U.Additive] {v : M ⟶ N} {c : X.A}

theorem map {B : Type} [SmallCategory B] [Abelian B] (V : B ⥤ C) [V.Additive] {M N : X.Sheaf B} {v : M ⟶ N} (h : HasSection (modMap (V ⋙ U) v).hom c) :
    HasSection (modMap U ((mapCoefficientsFunctor _ V).map v)).hom c := by with_unfolding_all exact h

theorem sum {ι : Type} [Fintype ι] {M' N' : ι → X.Sheaf C} {u : ∀ i, M' i ⟶ N' i} (h : ∀ i, HasSection (modMap U (u i)).hom c) (a : Bicone M')
    (b : Bicone N') (total : ∑ i, b.π i ≫ b.ι i = 𝟙 _) {v} (w : ∀ i, a.ι i ≫ v = u i ≫ b.ι i) : HasSection (modMap U v).hom c := by
  choose s e using h
  refine ⟨∑ i, (modMap U (a.ι i)).hom ∘ₗ s i ∘ₗ (modMap U (b.π i)).hom, fun m => ?_⟩
  replace w (i m) : (modMap U v).hom ((modMap U (a.ι i)).hom m) = (modMap U (b.ι i)).hom ((modMap U (u i)).hom m) := by simpa using congr(modMap U $(w i) m)
  have := map_sum (AddMonoidHom.mk' (fun f : b.pt ⟶ b.pt => (modMap U f).hom) (modMap_add U)) (fun i => b.π i ≫ b.ι i) .univ
  simp only [LinearMap.sum_apply, map_sum, LinearMap.comp_apply, w, e, map_smul, ← Finset.smul_sum]
  exact congrArg _ (by simpa [total] using congr($this m).symm)

theorem similar {A : Type*} [Category A] {F T : A ⥤ X.Sheaf C} {d s} (sim : Theta.Similar F T d s) (mem : s ∈ X.deg (d + d)) {M N : A} {v : M ⟶ N}
    (h : HasSection (modMap U (T.map v)).hom c) : HasSection (modMap U (F.map v)).hom (s * c) := by
  have ex {M N : X.Sheaf C} (u : M ⟶ N.twist d) : ∃ l : M.mod U →ₗ[X.A] N.mod U, ∀ g m, l (M.of U g m) = N.of U (g + d) (U.map (u.app g) m) :=
    let ⟨τ, e⟩ := Poles.exists_twist N U d
    ⟨τ.toLinearMap ∘ₗ (modMap U u).hom, fun _ _ => (congrArg τ (modMap_of ..)).trans (e ..)⟩
  obtain ⟨o, ho⟩ := ex (sim.out N)
  choose i hi using fun M => ex (sim.into M)
  have a : (modMap U (F.map v)).hom ∘ₗ i M = i N ∘ₗ (modMap U (T.map v)).hom := linear_ext fun g m => by
    simpa [hi] using congr(U.map $(sim.map_into v g) m).symm
  have b : i N ∘ₗ o = s • .id := linear_ext fun g m => by
    simpa [hi, ho, (F.obj N).smul_of U mem (show d + d + g = g + d + d by abel)] using congr(U.map $(sim.out_into N g) m)
  obtain ⟨t, e⟩ := h
  refine ⟨i M ∘ₗ t ∘ₗ o, fun m => (LinearMap.congr_fun a _).trans ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, e, map_smul, mul_comm, mul_smul]; exact congrArg _ (LinearMap.congr_fun b m)

theorem homDeg {σ : X.Form} (h : HasSection (modMap U v).hom σ.val) : ∃ s ∈ (N.mod U).homDeg (M.mod U) σ.deg, ∀ m, modMap U v (s m) = σ.val • m := by
  obtain ⟨s, e⟩ := h
  refine ⟨N.descLin U (fun a => .mk' (fun m => (M.mod U).proj (a + σ.deg) (s (N.of U a m))) (by simp)) fun a b x i m => ?_, fun a _ i => ?_, fun m => ?_⟩
  · simp only [AddMonoidHom.mk'_apply]; rw [N.of_act U i, s.map_smul, ← Mod.proj_add_smul _ i, ← add_assoc, sub_add_cancel]
  · obtain ⟨m, rfl⟩ := (N.mem_deg U).1 i
    rw [descLin_of]; exact Mod.proj_mem ..
  · induction m using mod_induction with
    | add _ _ a b => simp only [smul_add, map_add, a, b]
    | of a m =>
      rw [descLin_of, AddMonoidHom.mk'_apply, ← Mod.proj_hom]
      exact (congrArg _ (e _)).trans (Mod.proj_of_mem _ (Mod.smul_mem' _ σ.mem (N.of_mem U m) (add_comm ..)))

end HasSection

variable {A : Type} [Fintype A] {C D : LenCat K} (M : Mean A C D)

theorem leftExact_mean {X Y Z : A → C} {f : ∀ a, X a ⟶ Y a} {g : ∀ a, Y a ⟶ Z a} (h : ∀ a, Mono (f a) ∧ Lift.Exact (f a) (g a)) :
    Mono (M.map f) ∧ Lift.Exact (M.map f) (M.map g) := by
  choose mono w exact using h
  have (G : Link.Avg A C D) : Mono (G.map f) := inferInstance
  refine ⟨this (.ofMean M), (M.map_comp ..).symm.trans ((congrArg _ (funext w)).trans (Link.Avg.ofMean M).map_zero),
    (ShortComplex.exact_iff_exact_up_to_refinements _).2 fun T y z => ?_⟩
  obtain ⟨x, e⟩ := ((Link.Avg.ofMean M).kernel_iff g y).1 z
  choose l q using fun a => (exact a).lift' _ (kernel.condition _)
  exact ⟨T, 𝟙 _, inferInstance, x ≫ M.map l, by simpa [← M.map_comp, q] using e.symm⟩

omit [Algebra k K] in
theorem hasSection_mean {D' : LenCat K} (V : D ⥤ D') [V.Additive] (U : D' ⥤ ModuleCat.{0} S) [U.Additive] {E F : A → X.Sheaf C} {v : ∀ a, E a ⟶ F a} {c}
    (h : ∀ a, HasSection (modMap ((M.T a).toFunctor ⋙ V ⋙ U) (v a)).hom c) : HasSection (modMap U ((mapCoefficientsFunctor _ V).map (M.hom v))).hom c :=
  .map V <| .sum (U := V ⋙ U) (c := c) (u := fun a => (mapCoefficientsFunctor _ (M.T a).toFunctor).map (v a)) (fun a => .map _ (h a)) (M.bicone E) (M.bicone F) (M.total F) (v := M.hom v)
    fun a => GrMod.hom_ext fun g => by simp [Mean.map]

section

variable {E F H : A → X.Sheaf C}

theorem map_scalar {Y : A → C} {f : ∀ a, Y a ⟶ Y a} {c : K} (h : ∀ a, f a = c • 𝟙 _) : M.map f = c • 𝟙 _ :=
  (congrArg M.map (funext h)).trans (((Link.Avg.ofMean M).map_smul c fun a => 𝟙 (Y a)).trans (congrArg _ M.map_id))

theorem scalar_mean (h : ∀ a, Scalar K (E a)) : Scalar K (M.sheaf E) := fun g c => map_scalar M (h · g c)

omit [Algebra k K]

theorem hom_id {u : ∀ a, E a ⟶ E a} (h : ∀ a, u a = 𝟙 _) : M.hom u = 𝟙 _ := (congrArg M.hom (funext h)).trans (GrMod.hom_ext fun _ => M.map_id)

theorem hom_comp {u : ∀ a, E a ⟶ F a} {v : ∀ a, F a ⟶ H a} {w : ∀ a, E a ⟶ H a} (h : ∀ a, w a = u a ≫ v a) : M.hom w = M.hom u ≫ M.hom v :=
  (congrArg M.hom (funext h)).trans (GrMod.hom_ext fun g => M.map_comp (fun a => (u a).app g) fun a => (v a).app g)

theorem hom_add {u v w : ∀ a, E a ⟶ F a} (h : ∀ a, w a = u a + v a) : M.hom w = M.hom u + M.hom v :=
  (congrArg M.hom (funext h)).trans (GrMod.hom_ext fun g => M.map_add (fun a => (u a).app g) fun a => (v a).app g)

theorem hom_scalar {u : ∀ a, E a ⟶ E a} {c : K} (h : ∀ a, u a = c • 𝟙 _) : M.hom u = c • 𝟙 _ :=
  GrMod.hom_ext fun g => map_scalar M fun a => GrMod.congr_app (h a) g

theorem leftExact_hom {u : ∀ a, E a ⟶ F a} {v : ∀ a, F a ⟶ H a} (h : ∀ a, Mono (u a) ∧ Lift.Exact (u a) (v a)) :
    Mono (M.hom u) ∧ Lift.Exact (M.hom u) (M.hom v) := leftExact_iff.2 fun g => leftExact_mean M fun a => leftExact_iff.1 (h a) g

theorem hom_square {E F F' H : A → X.Sheaf C} {u : ∀ a, E a ⟶ F a} {v : ∀ a, F a ⟶ H a} {u' : ∀ a, E a ⟶ F' a} {v' : ∀ a, F' a ⟶ H a}
    (h : ∀ a, u a ≫ v a = u' a ≫ v' a) : M.hom u ≫ M.hom v = M.hom u' ≫ M.hom v' :=
  GrMod.hom_ext fun g => (Link.Avg.ofMean M).comm fun a => GrMod.congr_app (h a) g

end

variable [P.Projective] {p : ℕ} [Fact p.Prime]

theorem scalar_theta {I} (F : P.Frames p I) (f : Variety.Map X P) {D' : ℕ → LenCat K} (T : ∀ n, LenFunctor K D (D' n) (((p : ℝ) ^ n) ^ P.dim)⁻¹) {M : X.Sheaf D}
    (h : Scalar K M) : Scalar K ((F.theta f T).obj M) := fun b c => by
  simpa [add_neg_eq_zero, GrMod.act_one] using F.theta_act f T (M := M) (a := b) (b := b) .univ (cond · 1 (-algebraMap k K c)) (cond · (algebraMap k _ c) 1)
    fun d => by simp [h _ c, GrMod.act_one]

end

end ArthurParameters.Tower.Match
