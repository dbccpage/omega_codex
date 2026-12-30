import Gln.AbelianVarieties.PadicPeriodBound.HadamardCones.Products

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace HadamardCones
open AbcFoundations HCone Hadamard HeightLimitLattices
universe u v w
variable {X : Type u} {Y : Type v} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y]

variable {K K' A A' B B' : Set X} {x x' y y' z w c κ F : X} {σ τ ρ : X → X} {r : X → Y} {E : IsometryFamily X}

namespace IsometryFamily
theorem fix_of {ι : Sort*} {s : ι → X → X} {h} : x ∈ (of s h).Fix ↔ ∀ i, s i x = x := forall_mem_range
theorem fix_closed (E : IsometryFamily X) : IsClosed E.Fix := (IsClosedConvex.all fun σ => IsClosedConvex.all fun h => cc_eq (E.iso σ h) Iso.id).1
theorem cone_fixedSet (E : IsometryFamily X) : IsClosedUnderAddSmul E.Fix := ⟨fun σ h => (E.iso σ h).zero, fun c x a σ h => by rw [(E.iso σ h).smul, a σ h],
  fun x a y b σ h => by rw [(E.iso σ h).box, a σ h, b σ h]⟩
theorem orb_le (h : x ∈ A) (s : ∀ σ ∈ E.S, ∀ y ∈ A, σ y ∈ A) : E.orb x ⊆ A := fun y m => by
  induction m with
  | refl => exact h
  | step a _ ih => exact s _ a _ ih
theorem cconv (E : IsometryFamily X) : IsClosedConvexNonempty E.Fix := ⟨E.fix_closed, E.cone_fixedSet.geodesically_convex, 0, E.cone_fixedSet.zero⟩
theorem mem_orb (E : IsometryFamily X) (x : X) : x ∈ E.orb x := IsometryFamily.Orb.refl
theorem norm_eq_and_inner_fixed_eq_of_mem_orbit (h : y ∈ E.orb x) : nrm y = nrm x ∧ ∀ m ∈ E.Fix, ip y m = ip x m :=
  orb_le (A := {y | nrm y = nrm x ∧ ∀ m ∈ E.Fix, ip y m = ip x m}) ⟨rfl, fun _ _ => rfl⟩
    (fun σ a y b => ⟨((E.iso σ a).nrm_eq y).trans b.1, fun m c => by rw [← b.2 m c, ← (E.iso σ a).cone_inner_map_map y m, c σ a]⟩) h
theorem orb_box (f : c ∈ E.Fix) (h : z ∈ E.orb (c ⊞₂ x)) : ∃ y ∈ E.orb x, z = c ⊞₂ y :=
  orb_le (A := {z | ∃ y ∈ E.orb x, z = c ⊞₂ y}) ⟨x, IsometryFamily.Orb.refl, rfl⟩
    (by rintro σ a _ ⟨y, b, rfl⟩; exact ⟨_, IsometryFamily.Orb.step a b, by rw [(E.iso σ a).box, f σ a]⟩) h
theorem average_mem_fix (E : IsometryFamily X) (x : X) : E.av x ∈ E.Fix := proj_mem E.cconv x
theorem mean_eq_self_of_mem_fixedSet (h : x ∈ E.Fix) : E.av x = x := proj_eq_self E.cconv h
theorem lipschitzWith_one_mean (E : IsometryFamily X) : LipschitzWith 1 E.av := proj_lip E.cconv
theorem norm_mean_le_and_inner_mean_eq_sq (E : IsometryFamily X) (x : X) : nrm (E.av x) ≤ nrm x ∧ ip x (E.av x) = nrm (E.av x) ^ 2 := ⟨by simpa [nrm, mean_eq_self_of_mem_fixedSet E.cone_fixedSet.zero] using E.lipschitzWith_one_mean.dist_le_mul x 0, (ip_proj_variance₂ E.cconv E.cone_fixedSet.2.1 x).1⟩
theorem inner_le_inner_average (h : y ∈ E.Fix) (x : X) : ip x y ≤ ip (E.av x) y := (ip_proj_variance₂ E.cconv E.cone_fixedSet.2.1 x).2 y h
theorem mean_eq_of_norm_mean_le (h : y ∈ E.Fix) (a : nrm y ^ 2 ≤ ip x y) (b : nrm (E.av x) ≤ nrm y) : E.av x = y := (eq_of_le (a.trans ((inner_le_inner_average h x).trans_eq (coneInner_comm _ _))) b).symm
theorem mean_eq_of_inner_fixed_le (h : y ∈ E.Fix) (a : nrm y ^ 2 ≤ ip x y) (b : ∀ m ∈ E.Fix, ip x m ≤ ip y m) : E.av x = y := eq_of_sq (by linarith [inner_le_inner_average h x, b _ (E.average_mem_fix x), (E.norm_mean_le_and_inner_mean_eq_sq x).2, coneInner_comm y (E.av x)])
theorem average_smul₃ (a : ℝ≥0) (x : X) : E.av (a • x) = a • E.av x := mean_eq_of_inner_fixed_le (E.cone_fixedSet.smul a (E.average_mem_fix x)) (by rw [coneInner_smul_smul, (E.norm_mean_le_and_inner_mean_eq_sq x).2, nrm_smul]; exact le_of_eq (by ring)) fun m h => by
  rw [coneInner_smul_left, coneInner_smul_left]; exact mul_le_mul_of_nonneg_left (inner_le_inner_average h x) a.2
theorem average_mem_of_closedConvex (h : IsClosedConvex K) (l : E.orb x ⊆ K) : E.av x ∈ K := by
  obtain ⟨u, f, n, i⟩ := least (fun σ : E.S => σ.1) (fun _ => univ) x fun σ z => ((E.iso _ σ.2).nrm_eq z).le
  rw [mean_eq_of_inner_fixed_le (fun σ a => f ⟨σ, a⟩ trivial) (n.trans_eq (coneInner_comm _ _)) fun m c => i _ (closedConvex_setOf_le_inner₂ m _) (le_refl (ip x m)) fun σ z a _ => by
    rwa [mem_setOf_eq, (norm_eq_and_inner_fixed_eq_of_mem_orbit (IsometryFamily.Orb.step σ.2 IsometryFamily.Orb.refl)).2 m c]]
  refine i {z | ∀ K, IsClosedConvex K → E.orb x ⊆ K → z ∈ K} (IsClosedConvex.all fun _ => IsClosedConvex.all fun a => IsClosedConvex.all fun _ => a) (fun _ _ a => a IsometryFamily.Orb.refl)
    (fun σ z a _ K b c => (a _ (b.pre (K := univ) ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial⟩ (E.iso _ σ.2).1.lipschitz
      fun x _ y _ => (E.iso _ σ.2).dist_eq x y) fun y m => ⟨trivial, c (IsometryFamily.Orb.step σ.2 m)⟩).2) K h l
theorem mean_eq_of_mem_orbit (h : y ∈ E.orb x) : E.av y = E.av x := mean_eq_of_inner_fixed_le (E.average_mem_fix x) (by rw [(norm_eq_and_inner_fixed_eq_of_mem_orbit h).2 _ (E.average_mem_fix x), (E.norm_mean_le_and_inner_mean_eq_sq x).2]) fun m c => ((norm_eq_and_inner_fixed_eq_of_mem_orbit h).2 m c).trans_le (inner_le_inner_average c x)
theorem le_norm_mean_sq_of_le_inner_orbit {a : ℝ} (h : ∀ y ∈ E.orb x, ∀ y' ∈ E.orb x, a ≤ ip y y') : a ≤ nrm (E.av x) ^ 2 := by
  rw [← coneInner_self]
  exact average_mem_of_closedConvex (closedConvex_setOf_le_inner₂ (E.av x) a) fun y b => by
    rw [mem_setOf_eq, coneInner_comm]; exact average_mem_of_closedConvex (closedConvex_setOf_le_inner₂ y a) fun z c => h z c y b
theorem norm_average_le₂ {s : ℕ → X} {m C : ℝ} (hm : 0 ≤ m) (o : ∀ i, s i ∈ E.orb x)
    (h : ∀ n : ℕ, nrm (boxSum s n) ^ 2 ≤ n ^ 2 * m ^ 2 + C * n) : nrm (E.av x) ≤ m := by
  have := mean_lim (p := E.av x) (c := nrm (E.av x) ^ 2) hm (fun i => by rw [coneInner_comm, (norm_eq_and_inner_fixed_eq_of_mem_orbit (o i)).2 _ (E.average_mem_fix x), (E.norm_mean_le_and_inner_mean_eq_sq x).2]) h
  simpa using le_add_sqrt (ε := 0) hm (by linarith)
theorem Comm.fix (k : E.Comm ρ) (i : Iso ρ) (h : ρ x = x) : ρ (E.av x) = E.av x := average_mem_of_closedConvex (K := {z | ρ z = z}) (cc_eq i Iso.id) (orb_le h fun σ a y b => (k σ a y).trans (congrArg σ b))
theorem map_average₂ {E' : IsometryFamily Y} (i : Iso r) (h : ∀ σ ∈ E.S, ∃ σ' ∈ E'.S, ∀ x, r (σ x) = σ' (r x)) (f : r (E.av x) ∈ E'.Fix) :
    E'.av (r x) = r (E.av x) := mean_eq_of_inner_fixed_le f (by rw [i.cone_inner_map_map, i.nrm_eq, (E.norm_mean_le_and_inner_mean_eq_sq x).2]) fun m c =>
  (average_mem_of_closedConvex ((closedConvex_setOf_le_inner₂ m _).pre (K := univ) ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial⟩ i.1.lipschitz fun x _ y _ => i.dist_eq x y)
    (orb_le ⟨trivial, le_refl (ip (r x) m)⟩ fun σ a y b => ⟨trivial, by
      obtain ⟨σ', a', e⟩ := h σ a
      rw [mem_setOf_eq, e, (norm_eq_and_inner_fixed_eq_of_mem_orbit (IsometryFamily.Orb.step a' IsometryFamily.Orb.refl)).2 m c]; exact b.2⟩)).2
end IsometryFamily

end HadamardCones
