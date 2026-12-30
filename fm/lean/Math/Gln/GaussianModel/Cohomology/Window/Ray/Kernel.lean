import Gln.GaussianModel.Cohomology.Window.Ray.KernelCriteria
import Gln.GaussianModel.Cohomology.Window.Ray.TotalComplex

noncomputable section
namespace GaussianCohomology.Window
open RamanujanBound RamanujanBound.Variety Function TensorProduct Filter FormMatrixWithCoefficients
variable {k : Type} [Field k] {X : Variety k} {Λ σ : Type} [Ring Λ] [Algebra k Λ] {S : X.System σ} {n : ℕ} (β : Bases X) {t : ℤ} {g : X.G}

theorem generated_system (S : X.System σ) : X.Generated S.deg := fun x => by
  obtain ⟨_, ⟨s, rfl⟩, n⟩ := Set.not_subset.1 fun l => x.relevant (S.irr_le.trans (x.isPrime.radical_le_iff.2 (Ideal.span_le.2 l)))
  exact ⟨_, S.mem s, n⟩

theorem exists_outer_sum {g g'} {z} (h : z ∈ (X.prod X).deg (g, g')) : ∃ f : β.idx g → X.A, (∀ i, f i ∈ X.deg g') ∧ ∑ i, outer (β.vec g i) (f i) = z :=
  outer_induction h (fun a ha b hb => ⟨fun i => β.coord g i a • b, fun _ => Submodule.smul_mem _ _ hb,
    show ∑ i, β.vec g i ⊗ₜ[k] (β.coord g i a • b) = a ⊗ₜ b by simp only [← smul_tmul, ← sum_tmul, β.sum ha]⟩)
    fun _ _ ⟨f, a, p⟩ ⟨f', b, q⟩ => ⟨f + f', fun i => add_mem (a i) (b i), p ▸ q ▸ (Finset.sum_congr rfl fun _ _ => tmul_add ..).trans Finset.sum_add_distrib⟩

variable (S n) in
abbrev Ray.line (t : ℤ) : FormMatrixWithCoefficients X (Ray.Alg S n) :=
  ⟨Unit, Unit, fun _ => 0, fun _ => 0, fun _ _ => Unit, fun _ _ _ => 1, fun _ _ _ => (Ray.univ S n).e t, fun _ _ _ => by simpa using X.one_mem⟩

theorem Ray.isKernel_line [X.Projective] (d : Test (Ray.Alg S n)) (t) : (line S n t).IsKernel d := by
  have β : Bases X := Classical.arbitrary _
  have idem := ((univ S n).ortho.idem t).eq
  have val {Λ : Type} [Ring Λ] [Algebra k Λ] (V : WindowAlgebraModule k Λ (Alg S n)) (x) : (line S n t).lin V x = along X _ ((V.act ((univ S n).e t)).restrictScalars k) x :=
    funext fun j => (lin_eq ..).trans (by simp [along_apply])
  refine ⟨β, _, X.polarises_pol, X.generated_pol, fun g => (X.polarises_pol.eventually_good X.O g).mono fun m G => ⟨?_, fun Λ _ _ V _ => ?_⟩⟩
  · refine Test.Corner.resolved (b := (0 : Matrix Empty _ _)) (c := (0 : Matrix Empty _ _)) ⟨idem, nofun, mul_part _ _ fun _ _ _ => idem, fun Λ _ _ V _ v h => ?_⟩
      ⟨idem, nofun, nofun, fun _ _ _ _ _ _ _ => by simp [eq_iff_true_of_subsingleton]⟩
    rw [ofCoords_injective β _ _ (((line S n t).lin_ofCoords β v).symm.trans ((val ..).trans (along_ofCoords β h))), V.mat_zero]
    exact ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  · refine (good_free V (d := (line S n t).dt) fun _ => by simpa using G).retract (Mod.incl ..) (Rep.toImage ((line S n t).hom V)).mod ?_
    rintro ⟨_, x, rfl⟩
    exact Subtype.ext ((val ..).trans (corner_lin (line S n t) V (fun _ _ _ => idem) x))

namespace RayCplx
variable (C : RayCplx S) (V : WindowAlgebraModule k Λ (Ray.Alg S n))

def second (j) (p : Fin (C.rank (j + 1))) (q : Fin (C.rank j)) : β.idx ((C.a j - C.a (j + 1)) • S.deg) → X.A := (exists_outer_sum β (C.mem' j p q)).choose

theorem second_mem (j p q i) : C.second β j p q i ∈ X.deg ((C.a j - C.a (j + 1)) • S.deg) := (exists_outer_sum β (C.mem' j p q)).choose_spec.1 i
theorem sum_second (j p q) : ∑ i, outer (β.vec _ i) (C.second β j p q i) = C.mat j p q := (exists_outer_sum β (C.mem' j p q)).choose_spec.2

abbrev kernel (n : ℕ) (t : ℤ) (j : ℕ) : FormMatrixWithCoefficients X (Ray.Alg S n) where
  src := Fin (C.rank (j + 1))
  tgt := Fin (C.rank j)
  ds _ := C.a (j + 1) • S.deg
  dt _ := C.a j • S.deg
  terms _ _ := β.idx ((C.a j - C.a (j + 1)) • S.deg)
  form := C.second β j
  coef _ _ i := (Ray.univ S n).e (t + C.a (j + 1)) * (Ray.univ S n).x (C.spans.poly (C.a j - C.a (j + 1)) (β.vec _ i))
  mem p q i := sub_smul (C.a j) _ S.deg ▸ C.second_mem β j p q i

theorem mul_coef (j p q i) : (Ray.univ S n).e (t + C.a (j + 1)) * (C.kernel β n t j).coef p q i = (C.kernel β n t j).coef p q i :=
  (mul_assoc ..).symm.trans (congrArg (· * _) ((Ray.univ S n).ortho.idem _).eq)

theorem coef_mul (j p q i) : (C.kernel β n t j).coef p q i * (Ray.univ S n).e (t + C.a j) = (C.kernel β n t j).coef p q i := by
  dsimp only
  rw [Ray.e_mul _ (C.spans.homog ..), Int.toNat_of_nonneg (C.pos j).le, add_add_sub_cancel, mul_assoc, ((Ray.univ S n).ortho.idem _).eq]

theorem act_one_tmul (e) (x : X.A ⊗[k] V) : (V.withForms X).act (1 ⊗ₜ e) x = ((V.act e).restrictScalars k).baseChange X.A x :=
  x.inductionOn (fun a v => congrArg (· ⊗ₜ[k] V.act e v) (one_mul a)) fun _ _ a b => (map_add ..).trans (.trans (congrArg₂ _ a b) (map_add ..).symm)

theorem lin_kernel (j) {x} (h : along X _ ((V.act ((Ray.univ S n).e (t + C.a (j + 1)))).restrictScalars k) x = x) :
    (C.kernel β n t j).lin V x = (V.withForms X).mat (C.op n j) x := funext fun q => by
  refine (lin_eq ..).trans (.trans (Finset.sum_congr rfl fun p _ => ?_) ((V.withForms X).mat_apply ..).symm)
  rw [op, Matrix.map_apply, ← C.sum_second β, map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [← act_act, ← along_apply _ x, h, C.spans.op_outer]
  exact (x p).inductionOn (fun _ _ => rfl) fun _ _ a b => by rw [map_add, smul_add, a, b]; exact (map_add ..).symm

theorem lin_lin (j x) : (C.kernel β n t j).lin V ((C.kernel β n t (j + 1)).lin V x) = 0 := by
  rw [C.lin_kernel β V j (corner_lin _ V (C.coef_mul β _) x), ← lin_corner _ V (C.mul_coef β _), C.lin_kernel β V _ (along_idem V ((Ray.univ S n).ortho.idem _) x)]
  exact C.op_op ..

def ExactAt (t : ℤ) (j : ℕ) (g : X.G) : Prop := ∀ x : _ → X.A ⊗[k] V, (∀ i, x i ∈ X.O.timesDeg V (g + C.a (j + 1) • S.deg)) →
  along X _ ((V.act ((Ray.univ S n).e (t + C.a (j + 1)))).restrictScalars k) x = x → (C.kernel β n t j).lin V x = 0 →
    ∃ y : _ → X.A ⊗[k] V, (∀ i, y i ∈ X.O.timesDeg V (g + C.a (j + 2) • S.deg)) ∧ (C.kernel β n t (j + 1)).lin V y = x

theorem corner {d : Test (Ray.Alg S n)} {j} (h : ∀ (Λ : Type) [Ring Λ] [Algebra k Λ] (V : WindowAlgebraModule k Λ (Ray.Alg S n)), d.Regular V → C.ExactAt β V t j g) :
    d.Corner k ((Ray.univ S n).e (t + C.a (j + 1))) ((C.kernel β n t (j + 1)).part β g) ((C.kernel β n t j).part β g) := by
  refine ⟨(Ray.univ S n).ortho.idem _, part_mul _ β (C.coef_mul β _), mul_part _ β (C.mul_coef β _), fun Λ _ _ V r v e => ⟨fun z => ?_, ?_⟩⟩
  · obtain ⟨y, m, q⟩ := h Λ V r (ofCoords β _ g v) (fun _ => β.element_mem_timesDeg _) (along_ofCoords β e) (((C.kernel β n t j).lin_ofCoords β v).trans (by rw [z, map_zero]))
    obtain ⟨w, rfl⟩ := exists_ofCoords β (d := (C.kernel β n t (j + 1)).ds) m
    exact ⟨w, ofCoords_injective β _ g (((C.kernel β n t (j + 1)).lin_ofCoords β w).symm.trans q)⟩
  · rintro ⟨w, rfl⟩
    refine ofCoords_injective β (C.kernel β n t j).dt g (((C.kernel β n t j).lin_ofCoords β _).symm.trans (.trans ?_ (map_zero _).symm))
    exact (congrArg _ ((C.kernel β n t (j + 1)).lin_ofCoords β w).symm).trans (C.lin_lin β V j _)

theorem eventually_isKernel [Fintype σ] [LinearOrder σ] [X.Projective] :
    ∀ᶠ t in atTop, ∀ᶠ n in atTop, ∀ d : Test (Ray.Alg S n), Ray.Tests d → (C.kernel β n t 0).IsKernel d := by
  obtain ⟨r, cd⟩ := X.exists_H_eq_zero
  choose D fin ex using C.exists_exact
  have fin := (Set.finite_Iic (r + 1)).biUnion fun j _ => fin j
  have hh := C.spans.1.polarises
  have good (g a) : ∀ᶠ m : ℕ in atTop, X.O.Good (g + m • S.deg + a) := by simpa only [add_right_comm] using hh.eventually_good X.O (g + a)
  filter_upwards [fin.eventually_all.2 fun d _ => eventually_gt_atTop (-d.1)] with t low
  filter_upwards [fin.eventually_all.2 fun d _ => tendsto_natCast_atTop_atTop.eventually_ge_atTop (t + d.1 + Fintype.card σ)] with n high d T
  refine ⟨β, _, hh, generated_system S, fun g => ?_⟩
  filter_upwards [eventually_forall_ge_atTop.2 (fin.eventually_all.2 fun d _ => good g d.2), (Set.finite_Iic (r + 1)).eventually_all.2 fun j _ => good g (C.a j • S.deg)] with m G G'
  have key (j) (l : j ≤ r + 1) (i) (hi : m ≤ i) (Λ : Type) [Ring Λ] [Algebra k Λ] (V : WindowAlgebraModule k Λ (Ray.Alg S n)) (R : d.Regular V) : C.ExactAt β V t j (g + i • S.deg) := fun x hx e z => by
    obtain ⟨w, hw, q⟩ := ex j n Λ V t _ (fun d h => have h := Set.mem_biUnion (s := .Iic (r + 1)) l h
      ⟨(T V).1 R _ (by have := low d h; omega) (high d h), G i hi d h⟩) x (fun i => ⟨hx i, (act_one_tmul ..).trans (congrFun e i)⟩) ((C.lin_kernel β V j e).symm.trans z)
    exact ⟨w, fun i => (hw i).1, (C.lin_kernel β V _ (funext fun i => (act_one_tmul ..).symm.trans (hw i).2)).trans q⟩
  refine ⟨(C.corner β (key 0 (by omega) m le_rfl)).resolved (C.corner β (key 1 (by omega) m le_rfl)), fun Λ _ _ V R => ?_⟩
  refine good_image cd hh.ample (F := fun j => (free V (C.kernel β n t j).dt).toMod) (fun j => ((C.kernel β n t j).hom V).mod)
    (fun j => FormMatrixWithCoefficients.corner V _ ((Ray.univ S n).e (t + C.a j))) (fun _ => along_idem V ((Ray.univ S n).ortho.idem _)) (fun j => lin_corner _ V (C.mul_coef β j))
    (fun j => corner_lin _ V (C.coef_mul β j)) (C.lin_lin β V) (fun j l => good_free V fun _ => G' j l) fun j l i x hx e z => ?_
  rw [add_assoc, ← add_smul] at hx
  exact (key j (by omega) (m + i) (by omega) Λ V R x ((mem_free V).1 hx) e z).imp fun _ => And.right

end RayCplx
end GaussianCohomology.Window
