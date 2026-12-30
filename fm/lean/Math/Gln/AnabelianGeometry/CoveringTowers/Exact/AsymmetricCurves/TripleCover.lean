import Gln.AnabelianGeometry.CoveringTowers.Exact.AsymmetricCurves.TrigonalStatements
import Gln.AnabelianGeometry.CoveringTowers.Exact.AsymmetricCurves.WreathProduct
import Gln.AnabelianGeometry.CoveringTowers.Example.Burau

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Curve

open Function Topology AnabelianReciprocity.Forms.HyperbolicCurveLGroup Wreath
open Tower.Example.Burau (loop loop_ext standardPush standardPush_mem)

variable {m : ℕ} {A B : Type} [Group A] [Finite A] [Group B] [Finite B]

def wordPush (m : ℕ) : List ℕ → Aut (ProSurface 0 (m + 1 + 1))
  | [] => 1
  | j :: w => (if h : j < m then standardPush ⟨j, h⟩ else 1) * wordPush m w

theorem wordPush_mem : ∀ w, wordPush m w ∈ pushes 0 (m + 1)
  | [] => one_mem _
  | _ :: w => mul_mem (by split_ifs; exacts [standardPush_mem _, one_mem _]) (wordPush_mem w)

section Tuples

variable [TopologicalSpace A] [DiscreteTopology A] (t : A)

def ofLoops (x : Fin m → A) : ProSurface 0 (m + 1 + 1) →ₜ* A :=
  Completion.lift <| AnabelianReciprocity.Forms.HyperbolicCurveLGroup.SurfaceGroup.lift (·.elim0) (·.elim0)
    (Fin.cons ((List.ofFn x).prod * t)⁻¹ (Fin.snoc x t)) <| by
      rw [AnabelianReciprocityLaw.surfaceWord, List.ofFn_succ (n := m + 1), List.ofFn_succ' (n := m)]
      simp [-Fin.succ_last, mul_assoc]

@[simp] theorem ofLoops_loop (x : Fin m → A) (i) : ofLoops t x (loop i) = Fin.snoc (α := fun _ => A) x t i := by
  rw [ofLoops, loop, Completion.lift_η, SurfaceGroup.lift_c, Fin.cons_succ]

theorem ofLoops_first (x : Fin m → A) : ofLoops t x (η (SurfaceGroup.c 0)) = ((List.ofFn x).prod * t)⁻¹ := by
  rw [ofLoops, Completion.lift_η, SurfaceGroup.lift_c, Fin.cons_zero]

theorem ofLoops_standardPush (x : ℕ → A) (j : Fin m) :
    ∀ y, ofLoops t (fun i : Fin m => x i) (standardPush j y) = ofLoops t (fun i : Fin m => pushMove t x j i) y := by
  have hτ (x : Fin m → A) : ofLoops t x (η Push.τ) = t := (ofLoops_loop t x (.last m)).trans (by simp)
  have hg (x : Fin m → A) (i : Fin m) : ofLoops t x (η (Push.gen (.inr (.inr i.succ)))) = x i :=
    (ofLoops_loop t x i.castSucc).trans (by simp)
  refine loop_ext ((ofLoops t _).comp (standardPush j).hom) _ (Fin.lastCases ?_ fun i => ?_)
  · change ofLoops t _ (standardPush j (η Push.τ)) = _
    simp [standardPush, hτ]
  · change ofLoops t _ (standardPush j (η (Push.gen (.inr (.inr i.succ))))) = _
    obtain h | rfl | h : (i < j ∧ j ≠ i) ∨ i = j ∨ (j < i ∧ j ≠ i ∧ ¬ i < j) := by omega
    all_goals simp [standardPush, Push.push_gen, Push.left, Push.right, Fin.val_inj, pushMove, mul_assoc, *]

theorem ofLoops_wordPush (x : ℕ → A) {w : List ℕ} (hw : ∀ j ∈ w, j < m) (y) :
    ofLoops t (fun i : Fin m => x i) (wordPush m w y) = ofLoops t (fun i : Fin m => w.foldl (pushMove t) x i) y := by
  induction w generalizing x with
  | nil => rfl
  | cons j w ih =>
    obtain ⟨hj, hw⟩ := List.forall_mem_cons.1 hw
    simp only [wordPush, hj, ↓reduceDIte, Aut.mul_apply, ofLoops_standardPush, ih _ hw, List.foldl_cons]

theorem eventually_ofLoops :
    ∀ᶠ α in 𝓝 (1 : Aut (ProSurface 0 (m + 1 + 1))), ∀ x y, ofLoops t x (α y) = ofLoops t x y :=
  Filter.eventually_all.2 fun x => (Filter.eventually_all.2 fun i => ((IsLocallyConstant.iff_continuous _).2
    ((map_continuous (ofLoops t x)).comp (Aut.continuous_apply (loop i)))).eventually_eq 1).mono
      fun α => loop_ext ((ofLoops t x).comp α.hom) (ofLoops t x)

end Tuples

def foxColouring (a : ℕ → A) : ProSurface 0 (m + 1 + 1) →ₜ* Wreath A :=
  ofLoops (reflection 0 1) fun i : Fin m => reflection 2 (a i)

@[simp] theorem foxColouring_loop_castSucc (a : ℕ → A) (i : Fin m) : foxColouring a (loop i.castSucc) = reflection 2 (a i) := by
  simp [foxColouring]

@[simp] theorem foxColouring_loop_last (a : ℕ → A) : foxColouring a (loop (.last m)) = reflection 0 1 := by simp [foxColouring]

theorem foxColouring_eq_map (φ : A →* B) (c : B) {a : ℕ → A} {b : ℕ → B} (h : ∀ i : Fin m, b i = φ (a i) * c) :
    ∀ y : ProSurface 0 (m + 1 + 1), foxColouring b y = map φ c (foxColouring a y) :=
  loop_ext _ ((map φ c).comp (foxColouring a)) <|
    Fin.lastCases (by simp [(map_reflection φ c 1).2]) fun i => by simp [(map_reflection φ c _).1, h]

def sheets : ProSurface 0 (m + 1 + 1) →* Equiv.Perm (Fin 3) :=
  .mk' (fun y => (foxColouring (fun _ => ()) y).perm) (by simp)

theorem perm_foxColouring (a : ℕ → A) (y : ProSurface 0 (m + 1 + 1)) : (foxColouring a y).perm = sheets y :=
  congr($(foxColouring_eq_map (a := a) (b := fun _ => ()) 1 1 (fun _ => rfl) y).perm).symm

@[simp] theorem sheets_castSucc (i : Fin m) : sheets (loop i.castSucc) = .swap 0 1 := by simp [sheets]

@[simp] theorem sheets_last : sheets (loop (.last m)) = .swap 1 2 := by simp [sheets]

theorem isLocallyConstant_sheets : IsLocallyConstant (sheets (m := m)) :=
  ((IsLocallyConstant.iff_continuous _).2 (map_continuous (foxColouring fun _ => ()))).comp perm

variable (m) in
def tripleCover : Subgroup (ProSurface 0 (m + 1 + 1)) := (MulAction.stabilizer _ (1 : Fin 3)).comap sheets

theorem mem_tripleCover {y} : y ∈ tripleCover m ↔ sheets y 1 = 1 := .rfl

theorem isOpen_tripleCover : IsOpen (tripleCover m : Set (ProSurface 0 (m + 1 + 1))) :=
  isLocallyConstant_sheets {s | s 1 = 1}

theorem mem_tripleCover_of_conj (y) (h : ∀ x, y * x * y⁻¹ ∈ tripleCover (m + 1) ↔ x ∈ tripleCover (m + 1)) :
    y ∈ tripleCover (m + 1) := by
  specialize h (loop (.last _) * loop (.castSucc 0) * loop (.last _))
  simp only [mem_tripleCover, map_mul, map_inv, sheets_castSucc, sheets_last] at h ⊢
  generalize sheets y = s at h ⊢
  revert s
  decide

def pair (i j : Fin m) : tripleCover m := ⟨loop i.castSucc * loop j.castSucc, by simp [mem_tripleCover]⟩

def monodromy (a : ℕ → A) : tripleCover m →* A :=
  .mk' (fun y => (foxColouring a y.1).label 1) fun _ y => by simp [perm_foxColouring, mem_tripleCover.1 y.2]

theorem monodromy_pair (a : ℕ → A) (i j : Fin m) : monodromy a (pair i j) = a i * (a j)⁻¹ := by
  simp [monodromy, pair]

theorem monodromy_eq_map (φ : A →* B) (c : B) {a : ℕ → A} {b : ℕ → B} (h : ∀ i : Fin m, b i = φ (a i) * c)
    (y : tripleCover m) : monodromy b y = φ (monodromy a y) := by
  simp [monodromy, foxColouring_eq_map φ c h, map_apply, perm_foxColouring, mem_tripleCover.1 y.2]

theorem eventually_foxColouring_wordPush (A : Type) [Group A] [Finite A] : ∀ᶠ α in 𝓝 (1 : Aut (ProSurface 0 (m + 1 + 1))),
    ∀ w (a a' : ℕ → A), (∀ j ∈ w, j < m) → Transforms w a a' → ∀ y,
      foxColouring a ((wordPush m w * α) y) = foxColouring a' y :=
  (eventually_ofLoops (reflection 0 (1 : A))).mono fun α hα w a a' hw h y =>
    (ofLoops_wordPush _ (fun i => reflection 2 (a i)) hw (α y)).trans (by rw [funext h, hα, foxColouring])

namespace FillsCuspsOfCover

variable [TopologicalSpace A] [DiscreteTopology A] {Δ : Type} [Group Δ] [TopologicalSpace Δ]

theorem exists_hom [T2Space Δ] {q : tripleCover m →ₜ* Δ} (H : FillsCuspsOfCover q) {a : ℕ → A}
    (ha : ∃ b, ((List.range m).map fun i => reflection 2 (a i)).prod = reflection 2 b) :
    ∃ f : Δ →ₜ* A, ∀ y, f (q y) = monodromy a y := by
  have : CompactSpace (tripleCover m) :=
    isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ isOpen_tripleCover).isCompact
  have continuous : Continuous (monodromy (m := m) a) := (continuous_of_discreteTopology
    (f := fun x : Wreath A => x.label 1)).comp ((map_continuous (foxColouring a)).comp continuous_subtype_val)
  have unramified : ∀ i, (foxColouring (m := m) a (η (SurfaceGroup.c i))).IsUnramified := by
    refine Fin.cases ?_ (Fin.lastCases ?_ fun i => ?_)
    · obtain ⟨b, hb⟩ := ha
      rw [foxColouring, ofLoops_first, List.ofFn_eq_map]
      rw [← List.map_coe_finRange_eq_range, List.map_map, comp_def] at hb
      exact hb ▸ isUnramified_rotation b
    · rw [← loop, foxColouring_loop_last]; exact isUnramified_reflection _ _
    · rw [← loop, foxColouring_loop_castSucc]; exact isUnramified_reflection _ _
  refine ⟨_, Tower.Profinite.descend_apply q H.surjective ⟨monodromy a, continuous⟩ <| H.ker.trans_le <|
    Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) (isClosed_singleton.preimage continuous)⟩
  rintro y ⟨i, k, h⟩
  exact (unramified i).label_eq_one (k := k) (by simpa using (foxColouring a).toMonoidHom.map_isConj h)
    (perm_foxColouring a y.1 ▸ y.2)

theorem exists_labels {q : tripleCover (m + 1) →ₜ* Δ} (H : FillsCuspsOfCover q) (f : Δ →ₜ* A) :
    ∃ a : ℕ → A, ∀ y, f (q y) = monodromy a y := by
  let u : Fin 3 → ProSurface 0 (m + 1 + 1 + 1) := ![loop (.castSucc 0), 1, loop (.last _)]
  have hu (i) : sheets (u i) 1 = i := by fin_cases i <;> simp [-Fin.castSucc_zero, -Fin.castSucc_zero', u]
  let s (y i) : tripleCover (m + 1) :=
    ⟨(u (sheets y i))⁻¹ * y * u i, by simp [mem_tripleCover, Equiv.symm_apply_eq, hu]⟩
  have hs (x y i) : s (x * y) i = s x (sheets y i) * s y i := Subtype.ext (by simp [s, mul_assoc])
  have labels : Continuous fun y i => f (q (s y i)) := continuous_pi fun i => (f.comp q).continuous.comp <|
    (((isLocallyConstant_sheets.comp fun σ => (u (σ i))⁻¹).continuous.mul continuous_id).mul
      continuous_const).subtype_mk _
  obtain ⟨F, hF⟩ : ∃ F : ProSurface 0 (m + 1 + 1 + 1) →ₜ* Wreath A, ∀ y, F y = ⟨fun i => f (q (s y i)), sheets y⟩ :=
    ⟨⟨.mk' (fun y => ⟨fun i => f (q (s y i)), sheets y⟩) fun x y => by ext <;> simp [hs],
      (((IsLocallyConstant.iff_continuous _).2 labels).comp₂ isLocallyConstant_sheets Wreath.mk).continuous⟩,
      fun _ => rfl⟩
  have unramified (j) : (F (loop j)).IsUnramified := fun k i hi => by
    rw [← map_pow, hF] at hi ⊢
    exact (congrArg f (H.ker.ge (subset_closure (Subgroup.subset_closure ⟨j.succ, k,
      isConj_iff.2 ⟨(u i)⁻¹, by simp only [s, show sheets (loop j ^ k) i = i from hi, inv_inv]; rfl⟩⟩)))).trans
        (map_one f)
  refine ⟨fun i => (F (loop (Fin.ofNat _ i).castSucc)).label 0, fun y => ?_⟩
  rw [monodromy, MonoidHom.mk'_apply, ← loop_ext F _ (Fin.lastCases ?_ fun i => ?_), hF]
  · simp [s, u, mem_tripleCover.1 y.2]
  · have : s (loop (.last _)) 1 = 1 := Subtype.ext (by simp [s, u])
    exact ((unramified _).eq_reflection (k := 0) (by simp [hF])).trans (by simp [hF, this])
  · exact ((unramified _).eq_reflection (k := 2) (by simp [hF])).trans (by simp)

end FillsCuspsOfCover

end MainClauses.AnabelianReciprocity.Tower.Exact.Curve
