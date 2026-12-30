import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.SectionCone
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.NearlyRegularSubmodule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.SpannedComplex

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Finset GenericFibreTheory.Rational Robustness.Ranks
open Language.Thick (coh len_coh)
open Transport.Frame (irreg)
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)

section
variable {C : Type*} [Category C] [Abelian C] [SemiLength C] {A T T' U V : C} {f : A ⟶ U} {g : A ⟶ V} {k : T ⟶ A}

def beyond (f : A ⟶ U) (g : A ⟶ V) : ℝ := rank (kernel.ι f ≫ g)

theorem rank_le_beyond (z : k ≫ f = 0) (g : A ⟶ V) : rank (k ≫ g) ≤ beyond f g := by
  rw [← kernel.lift_ι f k z, Category.assoc]; exact rank_comp_le_right ..

omit [SemiLength C] in
theorem zero_of_exact {S : ShortComplex C} (h : S.Exact) {k : T ⟶ S.X₂} {c : S.X₂ ⟶ V} (a : k ≫ S.g = 0) (b : S.f ≫ c = 0) : k ≫ c = 0 := by
  obtain ⟨_, t, _, x, e⟩ := h.exact_up_to_refinements k a
  exact zero_of_epi_comp t (by rw [reassoc_of% e, b, comp_zero])

theorem beyond_le : beyond f g ≤ len A - rank f := (rank_le_src _).trans (len_kernel f).le

theorem beyond_comp (k : V ⟶ T) : beyond f (g ≫ k) ≤ beyond f g := by rw [beyond, ← Category.assoc]; exact rank_comp_le_left ..

theorem comp_beyond (k : U ⟶ T) : beyond (f ≫ k) g ≤ beyond f g + (len U - rank k) := by
  have a := rank_sylvester (kernel.ι (kernel.ι (f ≫ k) ≫ f)) (kernel.ι (f ≫ k) ≫ g)
  rw [rank_of_mono (kernel.ι _), len_kernel, ← Category.assoc] at a
  linarith [rank_le_beyond (f := f) (k := kernel.ι (kernel.ι (f ≫ k) ≫ f) ≫ kernel.ι (f ≫ k)) (by simp) g,
    rank_add_rank_le (f := kernel.ι (f ≫ k) ≫ f) (g := k) (by simp), show beyond (f ≫ k) g = rank (kernel.ι (f ≫ k) ≫ g) from rfl]

theorem beyond_epi (k : T ⟶ A) [Epi k] : beyond f g ≤ beyond (k ≫ f) (k ≫ g) := by
  obtain ⟨_, t, _, x, e⟩ := surjective_up_to_refinements_of_epi k (kernel.ι f)
  simpa [← reassoc_of% e, beyond] using rank_le_beyond (f := k ≫ f) (k := x) (by simp [← reassoc_of% e]) (k ≫ g)

theorem rank_le_of_image {m : T' ⟶ A} (e : (k ≫ f) ≫ cokernel.π (m ≫ f) = 0) (z : m ≫ g = 0) : rank (k ≫ g) ≤ beyond f g := by
  obtain ⟨_, t, _, x, h⟩ := (ShortComplex.exact_cokernel (m ≫ f)).exact_up_to_refinements _ e
  simpa [z] using rank_le_beyond (f := f) (k := t ≫ k - x ≫ m) (by simpa [sub_eq_zero] using h) g

end

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r N : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {X Y : 𝔸.Mod R} {Z M M' : GrMod 𝒜 (Spaces R)} {h : G} {e : ℝ}

theorem kernel_app (f : M ⟶ M') (c) : (kernel.ι f).app c ≫ f.app c = 0 := congrArg (GrMod.Hom.app · c) (kernel.condition f)

theorem exists_cospan (u : Z ⟶ M') (v : Z ⟶ M) : ∃ (P : _) (x : M ⟶ P) (y : _), v ≫ x = u ≫ y ∧ ∀ c, len (M.obj c) ≤ rank (x.app c) + beyond (u.app c) (v.app c) := by
  let k := cokernel.desc (kernel.ι u) (v ≫ cokernel.π (kernel.ι u ≫ v)) (by rw [← Category.assoc, cokernel.condition])
  refine ⟨_, cokernel.π _ ≫ pushout.inl k (Abelian.factorThruCoimage u), pushout.inr .., by simpa [k] using cokernel.π _ ≫= pushout.condition (f := k) (g := Abelian.factorThruCoimage u),
    fun c => ?_⟩
  rw [GrMod.comp_app, rank_comp_mono, rank_cokernel, GrMod.comp_app]
  linarith [rank_le_beyond (kernel_app u c) (v.app c)]

variable [Module ℝ G] [NeZero r] {A : Rich 𝔸}

variable (r N) in
def spread : ℝ := (r + 2) ^ N * (2 ^ (r + 1) * (r + 2))

section
variable (am : IsAmple A h) (reg : ∀ n ∈ Icc 1 (N + r + 1), irreg X (n • h) ≤ e)
include am reg

theorem flaws_le : ∀ n ∈ Icc 1 N, koszulHomologyLength₃ am.axes (coh 0 X) (n • h) ≤ 2 ^ (r + 1) * (r + 2) * e := fun n m =>
  defect_coh_le_of_irreg_le fun k l => add_smul n k h ▸ reg (n + k) (by grind)

omit am reg [NeZero r] in
theorem le_weight (p : 0 ≤ e) : e ≤ 2 ^ (r + 1) * (r + 2) * e :=
  le_mul_of_one_le_left p (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (le_add_of_nonneg_of_le r.cast_nonneg one_le_two))

theorem spread_up (big : r < N) (f : coh 0 X ⟶ M) (l : rank (f.app ((r + 1) • h)) ≤ e) : rank (f.app (N • h)) ≤ spread r N * e :=
  (rank_up (𝔸 := am.axes) f r.lt_add_one (flaws_le am reg) (l.trans (le_weight ((rank_nonneg _).trans l))) big le_rfl).trans (mul_assoc ..).ge

theorem spread_down (f : coh 0 X ⟶ M) (l : len ((coh 0 X).obj (N • h)) ≤ rank (f.app (N • h)) + e) {n} (m : n ∈ Icc 1 N) :
    len ((coh 0 X).obj (n • h)) ≤ rank (f.app (n • h)) + spread r N * e := by
  have key c : len ((coh 0 X).obj c) = rank ((kernel.ι f).app c) + rank (f.app c) := len_of_exact ((ShortComplex.exact_kernel f).map (GrMod.eval _ _ c))
  have pos : 0 ≤ e := by linarith [rank_le_src (f.app (N • h))]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (mem_Icc.1 m).2
  rw [key, add_comm, spread, mul_assoc, add_le_add_iff_left]
  refine rank_down (𝔸 := am.axes) (n := k) (q := k) (kernel.ι f) (fun j _ => add_smul n j h ▸ flaws_le am reg (n + j) (by grind)) ?_ le_rfl |>.trans ?_
  · exact add_smul n k h ▸ le_trans (by linarith [key ((n + k) • h)]) (le_weight pos)
  gcongr
  exacts [le_add_of_nonneg_of_le r.cast_nonneg one_le_two, k.le_add_left n]

end

set_option maxHeartbeats 600000 in
variable (r) in
theorem exists_target {b : ℕ} (m : b ∈ Icc 1 N) : ∃ K ≥ N, ∃ C ≥ 0, ∀ (i : Frame.Case r) {h}, IsAmple i.A h → ∀ {F Q : i.𝔸.Mod i.c.R} {P} (x : coh 0 Q ⟶ P) (y : coh 0 F ⟶ P) {e},
    0 ≤ e → (∀ n ∈ Icc 1 K, irreg F (n • h) ≤ e ∧ irreg Q (n • h) ≤ e ∧ len ((coh 0 Q).obj (n • h)) ≤ rank (x.app (n • h)) + e) →
      ∃ (W : _) (p : F ⟶ W) (P' : _) (x' : P ⟶ P') (y' : _), y ≫ x' = cohMap p ≫ y' ∧ (∀ n ≤ N, ∀ j < 0, W.obj.hl (n • h) j = 0) ∧
        (kernel.ι y ≫ cohMap p).app (b • h) = 0 ∧ len ((coh 0 Q).obj (N • h)) ≤ rank ((x ≫ x').app (N • h)) + C * e := by
  obtain ⟨c, far, hull⟩ := exists_hull r (mem_Icc.1 m).2
  obtain ⟨q, le, C, C1, range⟩ := exists_range r ((r + 2) * c)
  have c0 := cost_twist_constant_pos r c
  refine ⟨q + (c + r + 1), by omega, spread r c * (1 + cost r c * C * C), by unfold spread; positivity, fun i h am F Q P x y e pos reg => ?_⟩
  obtain ⟨τ, k⟩ := range i am
  have cut := τ.isCut (-(1 / 10)) F
  have clean : Clean i.A ((r + 2) • c • h) 0 (τ.hi (-(1 / 10)) F).obj := mul_smul (r + 2) c h ▸ k.clean cut.above.mono
  obtain ⟨O, j, o, mono, kill, inside⟩ := hull i am (kernel.ι y ≫ cohMap (τ.hiπ (-(1 / 10)) F)) clean
  obtain ⟨P', x', y', eq, inj⟩ := exists_cospan (cohMap (τ.hiπ _ F ≫ toCone j)) y
  refine ⟨_, _, P', x', y', eq, fun n l => zero_of_mono (tri_cone j) (mono n l) (o (nef_sub am.nef l)) (clean (by rw [← mul_smul]; exact nef_sub am.nef (by nlinarith))),
    by simpa using kill, ?_⟩
  rw [mul_assoc]
  refine spread_down am (fun n l => (reg n (by grind)).2.1.trans (le_mul_of_one_le_left pos (le_add_of_nonneg_right (by positivity)))) _ ?_ (by grind)
  have small : beyond ((cohMap (τ.hiπ _ F ≫ toCone j)).app (c • h)) (y.app _) ≤ cost r c * (C * (C * e)) := by
    refine (rank_le_of_image (f := (cohMap (τ.hiπ (-(1 / 10)) F)).app _) ?_ (kernel_app y _)).trans (beyond_le.trans ?_)
    · exact zero_of_exact (exact_tri (tri_cone j) (c • h)) (by dsimp only; rw [Category.assoc, ← GrMod.comp_app, ← cohMap_comp, kernel.condition]) inside
    grw [len_tri cut.tri, add_sub_cancel_right, rank_le_src, len_le_row, row_le am.nef (K := c) (by rw [Nat.cast_smul_eq_nsmul]; exact .refl (nsmul_mem am.nef c)), k.le_mass,
      k.lo_le fun n l => (neg_le_irreg ..).trans (reg n (by have := Nat.le_mul_of_pos_left c (r + 1).succ_pos; grind)).1]
  linarith [rank_sylvester (x.app (c • h)) (x'.app _), inj (c • h), (reg c (by grind)).2.2, show rank ((x ≫ x').app (c • h)) = rank (x.app _ ≫ x'.app _) from rfl]

end FormsAsCovers.Summit.Far.Subquotient₃
