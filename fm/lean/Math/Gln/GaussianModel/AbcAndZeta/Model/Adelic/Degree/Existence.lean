import Gln.ForMathlib.Analysis.Normed.MarkovKakutani
import Gln.GaussianModel.AbcAndZeta.Model.Adelic.Degree.SubspaceHeight
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Model.Laws

open NumberField ValuedModule RankModule Matrix SubspaceHeight Presentation Discrete

noncomputable section

variable {K : Type} [Field K] [NumberField K] {G : GaussianModel K} {L : GlobalLattices G.action}
  {ι κ : Type} [Fintype ι] [Fintype κ] {S : G.M.Sub κ}

theorem SubspaceHeight.boxDeg_eq_of_invariant {d : SubspaceHeight L G.definableSubspaces}
    (invariant : ∀ (g : LocalPerm) {ι : Type} [Fintype ι], ∀ A ∈ G.definableSubspaces ι,
      d.η (g • A) = d.η A)
    (ϱ) (g : LocalPerm) : d.boxDeg ϱ (g • S) = d.boxDeg ϱ S := by
  let D (S) := {c | ∃ (P : d.Presentation κ) (x : ℝ),
    P.image = S ∧ P.FitsIn x ϱ ∧ P.deg - Real.log x * dim S = c}
  have subset (g : LocalPerm) (S) : D S ⊆ D (g • S) := by
    rintro _ ⟨P, x, rfl, ⟨pos, fits⟩, rfl⟩
    let σ := G.action (.ofLocalPerm g)
    let Q : d.Presentation κ := ⟨σ.app P.A, P.p, G.smul_mem_definableSubspaces g P.mem⟩
    have image_eq : Q.image = g • P.image := (σ.app_map ..).symm
    have kernel_eq : Q.kernel = g • P.kernel := (σ.app_infKer ..).symm
    have index_eq : Q.index = P.index := by
      simp only [Q, σ, index, PlaceModule.IntegralStructure.index, L.truncatedIndex_app]
    have deg_eq : Q.deg = P.deg := by
      rw [Presentation.deg, kernel_eq, index_eq, invariant g _ P.kernel_mem, Presentation.deg]
      exact congrArg _ (invariant g _ P.mem)
    have dim_eq : dim (g • P.image) = dim P.image := σ.dim_app _
    exact ⟨Q, x, image_eq, ⟨pos, fits⟩, by rw [deg_eq, dim_eq]⟩
  have back : D (g • S) ⊆ D S := by simpa using subset g⁻¹ (g • S)
  exact congrArg sSup (back.antisymm (subset g S))

variable (G) in
structure GaussianModel.Definable where
  {ι : Type}
  [fintype : Fintype ι]
  sub : G.M.Sub ι
  mem : sub ∈ G.definableSubspaces ι

attribute [instance] GaussianModel.Definable.fintype

instance : Zero G.Definable := ⟨⟨_, G.isClosedUnderMatrices_definableSubspaces.bot Empty⟩⟩

instance : Add G.Definable :=
  ⟨fun A B => ⟨_, G.isClosedUnderMatrices_definableSubspaces.directSum A.mem B.mem⟩⟩

instance : SMul LocalPerm G.Definable := ⟨fun g A => ⟨_, G.smul_mem_definableSubspaces g A.mem⟩⟩

namespace GlobalLattices

attribute [local simp] Sub.ext_iff Sum.exists_fun_iff_exists_elim Sub.mem_map_selectionMatrix

local notation "Built" => IsBuiltFrom L (Set.range G.step)

theorem isBuiltFrom_box {U : κ → G.M.Sub Unit} (mem : ∀ i, U i ∈ Set.range G.step) :
    Built (.box U) (⊥ : G.M.Sub Empty) (Fintype.card κ * Real.log 2) := by
  simpa using IsBuiltFrom.box mem (.map .inr .refl (by simp))

theorem isBuiltFrom_zero : Built (⊥ : G.M.Sub Empty) S 0 :=
  .map Empty.elim .refl (Subsingleton.elim ..)

theorem exists_isBuiltFrom (definable : S ∈ G.definableSubspaces κ) :
    ∃ c, Built S (⊥ : G.M.Sub Empty) c := by
  classical
  obtain ⟨w, rfl⟩ := PositivePrimitiveFormula.exists_eval_eq (R := 𝓞 K) G.bot_mem_range_step definable
  let k := fromBlocks w.eqn 0 w.out (-1 : Matrix κ κ (𝓞 K))
  have solves (x y) : (k.mapAlgebraMap K).onTuples G.M.Carrier (Sum.elim x y) = 0 ↔
      (w.eqn.mapAlgebraMap K).onTuples _ x = 0 ∧ (w.out.mapAlgebraMap K).onTuples _ x = y := by
    simp [k, fromBlocks_map, onTuples_fromBlocks, Matrix.map_neg, onTuples_neg, add_neg_eq_zero,
      Sum.elim_eq_zero_iff]
  let U : w.Var ⊕ κ → G.M.Sub Unit := Sum.elim (G.step <| w.label ·) ⊤
  have value : w.eval (algebraMap ..) G.step =
      ((Sub.box U).infKer (k.mapAlgebraMap K)).map (selectionMatrix K .inr) := by
    simp [U, solves, PositivePrimitiveFormula.mem_eval]
  have steps : ∀ i, U i ∈ Set.range G.step :=
    Sum.rec (fun _ => ⟨_, rfl⟩) fun _ => G.top_mem_range_step
  have cut : Built (w.eval (algebraMap ..) G.step) (.box U) k.hadamardSize :=
    .infKer k ∅ 0 (.map .inr .refl value) (by simp)
  exact ⟨_, (isBuiltFrom_box steps).trans cut⟩

local notation "prices" => fun B A : GaussianModel.Definable G =>
  Built (GaussianModel.Definable.sub B) (GaussianModel.Definable.sub A)

variable (hadamard : HadamardBound L (Set.range G.step))
include hadamard

theorem HadamardBound.isIncrementBoundRelationPrice_of_hadamard : IsIncrementBoundRelationPrice prices where
  trans := .trans
  add_right built E := built.directSum E.sub
  add_right_comm _ _ _ := .swap .refl
  zero_add B := by
    let B' := (⊥ : G.M.Sub Empty).directSum B.sub
    show Built B' B.sub 0 ∧ Built B.sub B' 0
    refine ⟨.map (Equiv.emptySum ..) .refl ?_, .map .inr .refl (by simp [B'])⟩
    simp [B', ← Equiv.eq_comp_symm, eq_iff_true_of_subsingleton]
    exact fun _ => .rfl
  from_zero A := exists_isBuiltFrom A.mem
  to_zero _ := ⟨0, isBuiltFrom_zero⟩
  bddBelow := ⟨0, hadamard⟩

theorem HadamardBound.exists_invariant :
    ∃ η ∈ additiveValues prices, ∀ (g : LocalPerm) A, η (g • A) = η A := by
  obtain ⟨φ, hφ, additive⟩ := hadamard.isIncrementBoundRelationPrice_of_hadamard.additiveValues_nonempty
  have same {ι} [Fintype ι] {A B : G.M.Sub ι} {hA hB} (eq : A = B) : φ ⟨A, hA⟩ = φ ⟨B, hB⟩ := by
    simp only [eq]
  have moved (g : LocalPerm) : (φ <| g • ·) ∈ additiveValues prices := by
    refine ⟨⟨?zero, fun A B x built => ?price⟩, fun A B => ?sum⟩
    case zero => exact (same (Reduction.app_bot _)).trans hφ.1
    case price => exact hφ.2 (g • A) (g • B) x (built.app (G.action_mem_range_step _))
    case sum => exact (same ((G.action _).isLax.map_directSum ..)).trans (additive (g • A) (g • B))
  have (I : Finset Site) : Fintype (localPermsOn I) := .ofFinite _
  let mean (I : Finset Site) : G.Definable → ℝ :=
    ∑ g : localPermsOn I, (Fintype.card (localPermsOn I) : ℝ)⁻¹ • (φ <| g.1 • ·)
  have mem (I) : mean I ∈ additiveValues prices :=
    convex_additiveValues.sum_mem (fun _ _ => by positivity) (by simp) fun g _ => moved g
  obtain ⟨η, hη, limit⟩ := hadamard.isIncrementBoundRelationPrice_of_hadamard.isCompact_additiveValues.ultrafilter_le_nhds
    (.map mean (.of .atTop)) (Filter.tendsto_principal.2 (.of_forall mem))
  replace limit := tendsto_pi_nhds.1 limit
  refine ⟨η, hη, fun k A => ?_⟩
  refine tendsto_nhds_unique_of_eventuallyEq (limit _) (limit _) (Ultrafilter.of_le _ ?_)
  filter_upwards [k.eventually_mem_localPermsOn] with I mem
  have product (g) : φ ((g * k) • A) = φ (g • k • A) := same (mul_smul g k A.sub)
  simp only [mean, Finset.sum_apply]
  exact Fintype.sum_equiv (.mulRight ⟨k, mem⟩) _ _ (by simp [product])

theorem HadamardBound.exists_invariant_subspaceHeight :
    ∃ d : SubspaceHeight L G.definableSubspaces, ∀ (g : LocalPerm) S, d.deg (g • S) = d.deg S := by
  classical
  obtain ⟨η, ⟨hη, additive⟩, invariant⟩ := hadamard.exists_invariant
  have closed := G.isClosedUnderMatrices_definableSubspaces
  have top_mem : ⊤ ∈ G.definableSubspaces Unit :=
    G.top_mem_range_step.elim fun p top => top ▸ mem_definableFrom _ p
  let d : SubspaceHeight L G.definableSubspaces :=
    { isClosedUnderMatrices := closed
      top_mem
      η A := if mem : A ∈ G.definableSubspaces _ then η ⟨A, mem⟩ else 0
      nonneg A hA := by simpa [hA, hη.1] using hη.2 ⟨A, hA⟩ 0 0 isBuiltFrom_zero
      directSum A hA B hB := by simpa [hA, hB, closed.directSum] using! additive ⟨A, hA⟩ ⟨B, hB⟩
      infKer_add_le A hA p s n := by
        have kernel := closed.infKer (p.mapAlgebraMap K) A hA
        have built : Built (A.infKer (p.mapAlgebraMap K)) A (p.hadamardSize - L.index s n p A) :=
          .infKer p s n .refl (by simp)
        simpa [hA, kernel, ← add_sub_assoc, le_sub_iff_add_le] using
          hη.2 ⟨A, hA⟩ ⟨_, kernel⟩ _ built
      top_le ι _ := by
        have built := isBuiltFrom_box (L := L) fun _ : ι => G.top_mem_range_step
        rw [← Sub.pow, Sub.top_pow] at built
        simpa [closed.top top_mem, hη.1] using hη.2 0 ⟨⊤, closed.top top_mem ι⟩ _ built }
  have same (g : LocalPerm) {ι : Type} [Fintype ι] (A) (hA : A ∈ G.definableSubspaces ι) :
      d.η (g • A) = d.η A := by
    simpa [d, hA, G.smul_mem_definableSubspaces g hA] using! invariant g ⟨A, hA⟩
  exact ⟨d, fun g S => by simp only [SubspaceHeight.deg, d.boxDeg_eq_of_invariant same]⟩

end GlobalLattices
