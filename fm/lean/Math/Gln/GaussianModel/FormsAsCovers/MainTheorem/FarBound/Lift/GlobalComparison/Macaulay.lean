import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.RegularityBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.Skoda

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Far.Lift.Wider
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport GenericFibreTheory.Rational Robustness.Ranks
open FormsAsCovers.Shear (sec)
open Language.Thick (coh)
open scoped Grand.GradedComplexes

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  [NeZero r] {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {A : Rich 𝔸}

section
open QuaternionForms Submodule
open scoped ENNReal
variable {R N ι : Type} [Ring R] [AddCommGroup N] [Module R N] (G : Gauge R) {x : ι → Module.End R N} {Y S : ℕ → Submodule R N}

variable (x Y) in
def Climbs : Prop := ∀ i n, Y n ≤ (Y (n + 1)).comap (x i)

theorem gauge_succ_le (comm : ∀ i j, Commute (x i) (x j)) (y : Climbs x Y) (s : Finset ι) (n : ℕ) (h : Climbs x S) (gen : ∀ n, G (Y (n + 1)) (S (n + 1) ⊔ ⨆ i ∈ s, (Y n).map (x i)) = 0) :
    (n + 1) * G (Y (n + 1)) (S (n + 1)) ≤ (n + s.card) * G (Y n) (S n) := by
  classical
  induction s using Finset.induction_on generalizing n S with
  | empty => simp [show G (Y (n + 1)) (S (n + 1)) = 0 by simpa using gen n]
  | insert i s out rest =>
    have swap (j v) : x i (x j v) = x j (x i v) := LinearMap.congr_fun (comm i j) v
    have split (n) (U) : G (Y (n + 1)) U = G (Y n) (U.comap (x i)) + G (Y (n + 1)) (U ⊔ (Y n).map (x i)) := by
      rw [← G.map_left, sup_comm, ← G.sup_left, sup_of_le_right (map_le_iff_le_comap.2 (y i n))]
    induction n using Nat.strong_induction_on generalizing S with | _ n ih =>
    have a := rest (S := fun n => S n ⊔ n.casesOn ⊥ fun n => (Y n).map (x i)) n (fun j n => sup_le (fun _ m => Submodule.mem_sup_left (h j n m)) (by
      rcases n with _ | n; exacts [bot_le, map_le_iff_le_comap.2 fun v m => Submodule.mem_sup_right ⟨_, y j n m, swap j v⟩]))
      fun n => by simpa only [Finset.iSup_insert, sup_assoc] using gen n
    have b : n * G (Y n) ((S (n + 1)).comap (x i)) + (n + 1) * G (Y (n + 1)) (S (n + 1) ⊔ (Y n).map (x i)) ≤ (n + s.card) * G (Y n) (S n) := by
      rcases n with _ | n
      · simpa using a
      rw [split n (S (n + 1)), mul_add]
      refine add_le_add ?_ a
      simpa [Finset.card_insert_of_notMem out, add_assoc, add_comm (1 : ℝ≥0∞)] using ih n n.lt_succ_self (S := fun n => (S (n + 1)).comap (x i))
        (fun j n v m => by simpa [swap] using h j _ m) fun n => nonpos_iff_eq_zero.1 ((G.anti_right (sup_le_sup_right (h i _) _)).trans (gen n).le)
    rw [split n, Finset.card_insert_of_notMem out]
    exact le_of_eq_of_le (by ring) ((add_le_add b (G.anti_right (X := Y n) (h i n))).trans_eq (by push_cast; ring))

end

theorem ofReal_reach {κ : Type} {V W : Spaces R} (f : κ → (V ⟶ W)) : .ofReal (reach f) = Grand.ParametrisedFamilies.gauge R (⨆ i, (Wild.onPoints (f i)).range) ⊥ := by
  obtain ⟨T, m, _, e, kill, lift⟩ := Wild.exists_subspace (⨆ i, (Wild.onPoints (f i)).range)
  refine .trans (congrArg _ (le_antisymm ((reach_le m fun i => lift _ (le_iSup (fun i => (Wild.onPoints (f i)).range) i)).trans (rank_le_src _)) (le_reach fun n _ _ k => ?_))) e
  rw [← rank_of_mono m, ← Abelian.monoLift_comp n m (kill _ (iSup_le fun i => LinearMap.range_le_ker_iff.2 ?_))]
  · exact rank_comp_le_mid ..
  rw [← Wild.onPoints_comp, ← k, Category.assoc, cokernel.condition, comp_zero]; exact congr($((Frame.points R).map_zero ..).hom)

variable (M M' : GrMod 𝒜 (Spaces R)) {a b c d g : G}

theorem act_pass (p : Axes.Form 𝒜) (x : B) (h : b + p.g = d) : M.act a b x ≫ M.act b d p.x = M.act a d (x * p.x) := by
  rw [← M.act_comp (b := a + p.g) (by simpa using p.mem), ← M.act_decompose a b x, ← M.act_decompose _ d x, show d - (a + p.g) = b - a by simp [← h],
    M.act_comp (Subtype.prop _), M.act_comp (by simpa using p.mem), p.central]

theorem act_swap (p : Axes.Form 𝒜) (x : B) (h : a + p.g = c) (k : b + p.g = d) : M.act a c p.x ≫ M.act c d x = M.act a b x ≫ M.act b d p.x := by
  rw [act_pass M p x k, M.act_comp (by simpa [← h] using p.mem)]

abbrev pair : GrMod 𝒜 (Spaces R) := ⟨fun a => M.obj a ⊞ M'.obj a, fun a b => .mk' (fun x => biprod.map (M.act a b x) (M'.act a b x)) fun _ _ => by apply biprod.hom_ext <;> simp,
  fun x n => by apply biprod.hom_ext <;> simp [M.act_of_ne x n, M'.act_of_ne x n], fun _ => by apply biprod.hom_ext <;> simp,
  fun c y x n => by apply biprod.hom_ext <;> simp [M.act_mul c y x n, M'.act_mul c y x n]⟩

variable {M} {κ : Type} {V : Spaces R} (u : κ → (V ⟶ M.obj a))

def spanned (c : G) : ℝ := reach fun i : κ × B => u i.1 ≫ M.act a c i.2

theorem spanned_le (p : Axes.Form 𝒜) (h : b + p.g = d) : spanned u b + rank (M.act b d p.x) ≤ spanned u d + len (M.obj b) :=
  (reach_le_comp ..).trans (add_le_add (Among.le fun _ _ z i => by rw [Category.assoc (u _), act_pass M p _ h]; exact z (i.1, _)) le_rfl)

theorem spanned_succ_le (step : IsAmple A g) (n : ℕ) : (n + 1) * spanned u (a + (n + 1 + (r + 1)) • g) ≤ (n + (r + 1)) * spanned u (a + (n + (r + 1)) • g) := by
  obtain ⟨s, deg, no⟩ : ∃ s : Fin (r + 1) → Axes.Form 𝒜, (∀ i, (s i).g = g) ∧ 𝔸.NoZero (.range fun k => (s k).x) :=
    ⟨fun i => { g := step.axes.h, x := step.axes.x i, mem := step.axes.mem i, central := step.axes.central i }, fun _ => step.axes_h, (inferInstance : Transport.Same 𝔸 step.axes).1⟩
  obtain ⟨d, e⟩ : ∃ d : ℕ → G, ∀ k, d k = a + (k + (r + 1)) • g := ⟨_, fun _ => rfl⟩
  have mem (i k) : (s i).x ∈ 𝒜 (d (k + 1) - d k) := by convert (s i).mem using 2; rw [e, e, deg]; module
  let N (k) := (Frame.points R).obj (M.obj (d k)).obj
  let U (k) : Submodule R (N k) := ⨆ i : κ × B, (Wild.onPoints (u i.1 ≫ M.act a (d k) i.2)).range
  let f (i k) : N k →ₗ[R] N (k + 1) := Wild.onPoints (M.act (d k) (d (k + 1)) (s i).x)
  let x (i) : Module.End R (∀ k, N k) := .pi fun | 0 => 0 | k + 1 => f i k ∘ₗ .proj k
  have key (i k) (W : Submodule R (N k)) : (W.map (.single R (N ·) k)).map (x i) = (W.map (f i k)).map (.single R (N ·) (k + 1)) := by
    rw [← Submodule.map_comp, ← Submodule.map_comp]; congr 1
    refine LinearMap.ext fun v => funext fun | 0 => by simp [x] | j + 1 => ?_
    obtain rfl | ne := eq_or_ne j k <;> simp [x, *]
  have next (i k) : (U k).map (f i k) = ⨆ j : κ × B, (Wild.onPoints (u j.1 ≫ M.act a (d (k + 1)) (j.2 * (s i).x))).range := (Submodule.map_iSup ..).trans <| iSup_congr fun j => by
    rw [← LinearMap.range_comp, ← Wild.onPoints_comp, Category.assoc, act_pass M _ _ (by rw [e, e, deg]; module)]
  have same (k) : Grand.ParametrisedFamilies.gauge R ((U k).map (.single R (N ·) k)) ⊥ = .ofReal (spanned u (d k)) := .trans (le_antisymm
    (by simpa using (Grand.ParametrisedFamilies.gauge R).map_le (.single R (N ·) k) (U k) ⊥)
    (by simpa [← Submodule.map_comp, LinearMap.proj_comp_single_same] using (Grand.ParametrisedFamilies.gauge R).map_le (.proj k) ((U k).map (.single R (N ·) k)) ⊥)) (ofReal_reach _).symm
  have le := gauge_succ_le (Grand.ParametrisedFamilies.gauge R) (x := x) (Y := fun k => (U k).map (.single R (N ·) k)) (S := fun _ => ⊥) (fun i j => ?comm)
    (fun i k => Submodule.map_le_iff_le_comap.1 ((key ..).trans_le (Submodule.map_mono ((next ..).trans_le (iSup_le fun j => le_iSup_of_le (j.1, j.2 * (s i).x) le_rfl)))))
    .univ n (fun _ _ => bot_le) fun k => (Grand.ParametrisedFamilies.gauge R).eq_zero (le_sup_of_le_right ?gen)
  case comm =>
    refine LinearMap.ext fun v => funext fun | 0 => rfl | 1 => by simp [x] | k + 2 => ?_
    change (f i (k + 1) ∘ₗ f j k) (v k) = (f j (k + 1) ∘ₗ f i k) (v k)
    rw [← Wild.onPoints_comp, ← Wild.onPoints_comp, M.act_comp (mem ..), M.act_comp (mem ..), (s i).central]
  case gen =>
    simp only [Finset.mem_univ, iSup_pos, key, ← Submodule.map_iSup]
    refine Submodule.map_mono (iSup_le fun j => ?_)
    obtain ⟨w, -, sum⟩ := (Chart.mk (A := A) (s 0) s (by simp [deg]) no (deg 0 ▸ step.nef)).skoda (a := (k + (r + 1)) • g) (x := DirectSum.decompose 𝒜 j.2 (d (k + 1) - a))
      (by simpa [deg, add_smul] using nsmul_mem step.nef k) (by rw [show _ + (s 0).g = d (k + 1) - a by rw [e, deg]; module]; exact Subtype.prop _)
    rw [← M.act_decompose, ← sum, map_sum, Preadditive.comp_sum]
    refine Finset.sum_induction _ (fun φ => (Wild.onPoints φ).range ≤ _) (fun φ ψ p q => ?_) ?_ fun i _ => le_iSup_of_le i ?_
    · rw [show Wild.onPoints (φ + ψ) = Wild.onPoints φ + Wild.onPoints ψ from congr($((Frame.points R).map_add).hom)]; exact (LinearMap.range_add_le ..).trans (sup_le p q)
    · rw [show Wild.onPoints (0 : V ⟶ M.obj (d (k + 1))) = 0 from congr($((Frame.points R).map_zero ..).hom)]; simp
    rw [next, (s i).central]; exact le_iSup_of_le (j.1, w i) le_rfl
  rw [same, same, e, e, Finset.card_fin] at le
  replace le := ENNReal.toReal_mono (by finiteness) le
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ spanned u _ from reach_nonneg _)] at le
  exact_mod_cast le

theorem spanned_add_le (ample : IsAmple A g) {m N : ℕ} (big : r + 1 ≤ m) (pos : 0 < N) :
    spanned u (a + m • g + (N : ℝ)⁻¹ • g) ≤ spanned u (a + m • g) + r * len (M.obj (a + m • g)) / N := by
  obtain ⟨n, e, le⟩ : ∃ n, n + (r + 1) = m * N ∧ N ≤ n + 1 := have : N + r ≤ m * N := by nlinarith
    ⟨m * N - (r + 1), by omega⟩
  have k := spanned_succ_le u (ample.smul (x := (N : ℝ)⁻¹) (by positivity)) n
  rw [add_right_comm n, e, succ_nsmul, ← add_assoc a, show (m * N) • (N : ℝ)⁻¹ • g = m • g by match_scalars; field_simp] at k
  grw [← show spanned u (a + m • g) ≤ _ from reach_le_len _]
  have : 0 ≤ spanned u (a + m • g) := reach_nonneg _
  refine le_trans (b := spanned u (a + m • g) + r * spanned u (a + m • g) / (n + 1)) ?_ (by gcongr; exact_mod_cast le)
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]; linarith

end FormsAsCovers.Summit.Far.Lift.Wider
