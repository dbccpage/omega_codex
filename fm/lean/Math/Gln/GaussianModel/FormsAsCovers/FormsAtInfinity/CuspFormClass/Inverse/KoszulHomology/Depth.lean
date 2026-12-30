import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Inverse.KoszulHomology.KoszulLengths
import Gln.GaussianModel.FormsAsCovers.NearClass.InverseImage.Cohomology

noncomputable section

namespace FormsAsCovers.Infinity.True.Inverse.Down

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes HomologicalComplex Tests.Mods
open CochainComplex (mappingCone)
open scoped ENNReal NNReal

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard

section

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] {K L M : GradedComplex 𝒜 R}

theorem saturated_cone {a} (f : K ⟶ L) (k : 𝔸.Saturated K a) (l : 𝔸.Saturated L a) : 𝔸.Saturated (mappingCone f) a := 𝔸.saturated_iff.2
  ((Near.Inverse.satAt 𝔸 R a).ext_of_isTriangulatedClosed₃ _ (DerivedCategory.mappingCone_triangle_distinguished f) (𝔸.saturated_iff.1 k) (𝔸.saturated_iff.1 l))

variable [BigLength R]

variable (𝔸) in
theorem Tri.isExt : Tri K L M → IsExt ((𝔸.Q R).obj K) ((𝔸.Q R).obj L) ((𝔸.Q R).obj M)
  | ⟨f, ⟨e⟩⟩ => (𝔸.isTri_cone f).isExt.of_iso (.refl _) (.refl _) (Functor.mapIso _ e.symm)

theorem nil_cone {z : Form 𝒜} {X Y Z : 𝔸.Large R} (t : IsExt X Y Z) : Nil z X → Nil z Y → Nil z Z
  | ⟨m, h⟩, ⟨n, k⟩ => nil_of_pow (n := n + m) <| nil_of_kills <| by
    have := kills_ext t.rot (show Kills (z ^ n) (𝟙 Y) from (Category.id_comp _).trans k) ((kills_shift 1).2 (show Kills (z ^ m) (𝟙 X) from (Category.id_comp _).trans h))
    simpa only [← pow_add, add_comm] using this

end

variable {B S : Type} [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : ℤ → S} [GradedRing 𝒜]
  {B' S' : Type} [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : ℤ → S'} [GradedRing 𝒜'] {R : Type} [Ring R] [BigLength R] {K L : GradedComplex 𝒜 R} {a j : ℤ} {r : ℕ}
  (c : Coords 𝒜 r) {l : List (Subring.center B)}

def all : List (Subring.center B) := .ofFn c.axes.cen

@[simp] theorem length_all : (all c).length = r + 1 := List.length_ofFn

theorem cohomologyLength_eq_of_saturated (s : c.axes.Saturated K a) : ((c.axes.Q R).obj K).hl a j = rl K a j := (cohomologyLength_of_saturated₂ s j).trans gradedHomologyLength_eq_elength_part.symm

theorem kl_saturated (s : ∀ a, c.axes.Saturated K a) : kl (all c) K a j = 0 := by
  suffices ∀ l : List (Fin (r + 1)), (∀ i, i ∈ l ∨ Nil (c.axes.form i) ((c.axes.Q R).obj K)) → kl (l.map c.axes.cen) K a j = 0 by
    rw [all, List.ofFn_eq_map]; exact this _ (by simp)
  intro l h
  induction l generalizing K with
  | nil => exact (cohomologyLength_eq_of_saturated c (s a)).symm.trans (Large.isZero_iff.1 (isZero_of_nil (s := .range c.x) (fun i => ⟨1, Ideal.subset_span ⟨i, by simp⟩⟩)
      (Set.forall_mem_range.2 fun i => ⟨c.axes.form i, rfl, by simpa using h i⟩)) a j)
  | cons k l ih =>
    refine ih (fun a => saturated_cone _ (c.axes.saturated_twist.2 (s _)) (s a)) fun i => ?_
    obtain (_ | ⟨_, m⟩) | n := h i
    · refine .inr ((nilClass _).iso (timesCone (c.axes.form k) (.refl ((c.axes.Q R).obj ((twistComplex 𝒜 R (-1)).obj K))) ≪≫ Functor.mapIso _
        (coneCorner ((NatIso.mapHomologicalComplex (twistAddF 𝒜 _ (-1) 1 0 rfl ≪≫ twistZeroF ..) _).app K) (hom_ext _ _ fun j => GrMod.hom_ext fun a => ?_)))
        (nil_of_pow (n := 2) (nil_of_kills (sq (c.axes.form k) ▸ kills_cone ..))))
      have this {u v : ℤ} (p : u = a) (q : v = a) : (K.X j).act (a + -1) u (c.x k) ≫ (K.X j).act u v 1 ≫ (K.X j).act v a 1 = (K.X j).act _ a (c.x k) := by subst p q; simp
      exact this (u := a + 1 + -1) (v := a + 0) (by simp) (by simp)
    · exact .inl m
    exact .inr (nil_cone ((tri_cone _).isExt _) ((nilClass _).iso ((c.axes.twistQ R (-1)).app K)
      (n.elim fun m z => nil_of_pow (n := m) (nil_of_kills (kills_twist_obj.2 ((Category.id_comp _).trans z))))) n)

theorem gradedHomologyLength_eq_zero_of_torsion (t : ∀ j, c.axes.torsion R (K.homology j)) (sub : l ⊆ all c) (h : ∀ b ≥ a + l.length, kl l K b (j - l.length) = 0) : rl K a j = 0 := by
  induction l generalizing K a j with
  | nil => simpa [kl] using h a
  | cons y l ih =>
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (sub (.head _))
  obtain ⟨j, rfl⟩ : ∃ k, k + 1 = j := ⟨j - 1, by simp⟩
  have z b (p : a ≤ b) : rl (koszul (c.axes.cen i) K) (b + 1) j = 0 := ih (fun j => let ⟨_, _, _, _, _, _, e, _⟩ := cone_exact (twistMulComplexHom (c.axes.cen i) K) j
    (c.axes.torsion R).prop_X₂_of_exact e (t j) ((c.axes.torsion R).prop_of_iso ((K.sc _).mapHomologyIso (GrMod.twistF 𝒜 _ (-1))).symm ((c.axes.tame_twist _).torsion _ (t _))))
    (List.cons_subset.1 sub).2 fun e q => by simpa [kl] using h e (by rw [List.length_cons]; omega)
  let N := K.homology (j + 1)
  have ker b (p : a ≤ b) : moduleLength R (N.act b (b + 1) (c.x i)).hom.ker = 0 := by
    suffices ∀ e, e = b + 1 + -1 → moduleLength R (N.act e (b + 1) (c.x i)).hom.ker = 0 from this _ (by simp)
    rintro _ rfl
    obtain ⟨_, δ, _, _, _, -, -, e⟩ := cone_exact (twistMulComplexHom (c.axes.cen i) K) j
    let u := (K.sc (j + 1)).mapHomologyIso (GrMod.twistF 𝒜 _ (-1))
    have w : u.inv ≫ homologyMap (twistMulComplexHom (c.axes.cen i) K) (j + 1) = (twistMulHom (c.axes.cen i)).app N ≫ ((K.sc _).mapHomologyIso (𝟭 _)).inv :=
      (Iso.eq_comp_inv _).2 ((Category.assoc ..).trans (NatTrans.app_homology (twistMulHom _) (K.sc (j + 1))).symm)
    refine le_zero_iff.1 ((moduleLength_mono fun m k => ?_).trans ((moduleLength_range_le ((δ ≫ u.hom).app (b + 1)).hom).trans (z b p).le))
    exact ((ShortComplex.moduleCat_exact_iff _).1 ((GrMod.exact_iff _).1 e (b + 1)) (u.inv.app (b + 1) m) (congr(($w).app (b + 1) m).trans
      ((congrArg (((K.sc _).mapHomologyIso (𝟭 _)).inv.app (b + 1)) k).trans (map_zero _)))).imp fun _ e =>
      (congrArg (u.hom.app (b + 1)) e).trans congr(($u.inv_hom_id).app (b + 1) m)
  have succ (n : ℕ) : N.act a (a + (n + 1 : ℕ)) (c.x i ^ (n + 1)) = N.act a (a + n) (c.x i ^ n) ≫ N.act _ _ (c.x i) := by
    rw [pow_succ', N.act_mul _ _ (SetLike.pow_mem_graded n (c.mem i)) (by simp [add_comm] : _ = a + n)]
  let V (n : ℕ) := (N.act a (a + n) (c.x i ^ n)).hom.ker
  have mono : Monotone V := monotone_nat_of_le_succ fun n => by simp only [V, succ]; exact LinearMap.ker_le_ker_comp ..
  refine (moduleLength_congr (LinearEquiv.ofTop (⨆ n, V n) (Submodule.eq_top_iff'.2 fun m => let ⟨n, e⟩ := t _ i a m; Submodule.mem_iSup_of_mem n (e _)))).symm.trans
    ((moduleLength_iSup_of_directed mono.directed_le).trans (iSup_eq_bot.2 fun n => ?_))
  induction n with
  | zero => have this e (h : e = a) : moduleLength R (N.act a e (c.x i ^ 0)).hom.ker = 0 := by subst h; rw [pow_zero, N.act_one]; exact elength_zero (ModuleCat.isZero_of_subsingleton (.of R (⊥ : Submodule R (N.obj e))))
            exact this _ (by simp)
  | succ n ih =>
    have k := ker (a + n) (by omega)
    rw [add_assoc] at k
    let f : V (n + 1) →ₗ[R] (N.act (a + n) (a + (n + 1)) (c.x i)).hom.ker := (N.act a (a + n) (c.x i ^ n)).hom.restrict fun m h => congr($(succ n) m).symm.trans h
    exact le_zero_iff.1 ((moduleLength_le_of_ker_le_range (f := Submodule.inclusion (mono n.le_succ)) (g := f) fun m h => ⟨⟨m, congrArg Subtype.val h⟩, rfl⟩).trans (add_eq_zero.2 ⟨ih, k⟩).le)

theorem cohomologyLength_eq_gradedHomologyLength_of_koszul (h : ∀ b > a + r, ∀ k ≤ j - r, kl (all c) K b k = 0) : ((c.axes.Q R).obj K).hl a j = rl K a j := by
  let f : K ⟶ _ := (c.axes.toCech R).app K
  have z k (p : k ≤ j) : kl [] (mappingCone f) a k = 0 := gradedHomologyLength_eq_zero_of_torsion c (fun j => by
    obtain ⟨g, δ, u, v, w, -, e, -⟩ := cone_exact f j
    have w' : cokernel.desc _ g u ≫ kernel.lift _ δ w = 0 := (cancel_epi (cokernel.π _)).1 ((cancel_mono (kernel.ι _)).1 (by simpa))
    refine (c.axes.torsion R).prop_X₂_of_exact (S := .mk _ _ w') ((ShortComplex.exact_iff_exact_up_to_refinements _).2 fun _ x z => ?_)
      (c.axes.isoMod_toCech K j).2 (c.axes.isoMod_toCech K _).1
    obtain ⟨_, π, _, y, e⟩ := e.exact_up_to_refinements x (by simpa using z =≫ kernel.ι _)
    exact ⟨_, π, ‹_›, y ≫ cokernel.π _, by simpa using e⟩) (List.Subset.refl _) fun b q => le_zero_iff.1 <| ((tri_cone f).le ..).2.1.trans <| by
      rw [length_all] at q ⊢
      rw [kl_saturated c (c.axes.saturated_cech K), h b (by omega) _ (by omega), add_zero]
  exact (cohomologyLength_congr₂ (asIso ((c.axes.Q R).map ((c.axes.toCech R).app K))) a j).trans ((cohomologyLength_eq_of_saturated c (c.axes.saturated_cech K a)).trans
    (le_antisymm (((tri_cone f).le [] a j).1.trans (by rw [z j le_rfl, add_zero]; rfl)) (((tri_cone f).le_left [] a j).trans (by rw [z _ (by omega), zero_add]; rfl))))

structure HasBoundedKoszulHomology (n b : ℕ) (m η : ℝ≥0) (K : GradedComplex 𝒜 R) : Prop where
  low : ∀ a < 0, ∀ j, rl K a j = 0
  amp (a j : ℤ) : n < |j| → kl (all c) K a j = 0
  first (a j : ℤ) : a ≤ n → kl (all c) K a j ≤ m
  rest (a j : ℤ) : n < a → a ≤ b → kl (all c) K a j ≤ η

def Ends (n : ℕ) (K : GradedComplex 𝒜 R) : Prop := ∀ a > (n : ℤ), ∀ j, kl (all c) K a j = 0

variable {c} {n k e : ℕ}

theorem Ends.homologyLength_le_of_koszul_le {x} (h : Ends c k K) (low : ∀ a < 0, ∀ j, rl K a j = 0) (le : ∀ a, kl (all c) K a j ≤ x) (p : k ≤ a + r) (q : a ≤ e) :
    ((c.axes.Q R).obj K).hl a j ≤ (e + 1) ^ (r + 1) * x :=
  (cohomologyLength_eq_gradedHomologyLength_of_koszul c fun b _ _ _ => h b (by omega) _).trans_le (by simpa using gradedHomologyLength_le_pow_mul low (fun a _ => le a) q)

end FormsAsCovers.Infinity.True.Inverse.Down
