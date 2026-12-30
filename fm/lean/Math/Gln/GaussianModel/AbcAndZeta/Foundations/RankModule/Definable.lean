import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Hom

namespace ValuedModule

variable {R : Type} [CommRing R] {M : RankModule R} {ι κ : Type} [Fintype ι] [Fintype κ]

namespace SubspaceFamily.IsClosedUnderMatrices

variable {𝒲 : M.SubspaceFamily} (h : 𝒲.IsClosedUnderMatrices)
include h

theorem map (t : Matrix κ ι R) (A : M.Sub ι) (hA : A ∈ 𝒲 ι) : A.map t ∈ 𝒲 κ := by
  simpa [Sub.mapSup_eq] using h.mapSup hA t (h.bot κ)

theorem infKer (t : Matrix κ ι R) (A : M.Sub ι) (hA : A ∈ 𝒲 ι) : A.infKer t ∈ 𝒲 ι :=
  h.infComap hA t (h.bot κ)

theorem sup {A B : M.Sub ι} (hA : A ∈ 𝒲 ι) (hB : B ∈ 𝒲 ι) : A ⊔ B ∈ 𝒲 ι := by
  classical
  simpa using h.mapSup hA 1 hB

theorem inf {A B : M.Sub ι} (hA : A ∈ 𝒲 ι) (hB : B ∈ 𝒲 ι) : A ⊓ B ∈ 𝒲 ι := by
  classical
  simpa using h.infComap hA 1 hB

theorem pi {τ : κ → Type} [∀ j, Fintype (τ j)] {e : (Σ j, τ j) ≃ ι} {S : ∀ j, M.Sub (τ j)}
    (hS : ∀ j, S j ∈ 𝒲 (τ j)) : Sub.pi e S ∈ 𝒲 ι := by
  classical
  rw [Sub.pi_eq_sup]
  exact Finset.sup_mem _ (h.bot _) (fun _ hB _ hC => h.sup hB hC) _ _ fun j _ => h.map _ _ (hS j)

theorem directSum {A : M.Sub ι} {B : M.Sub κ} (hA : A ∈ 𝒲 ι) (hB : B ∈ 𝒲 κ) :
    A.directSum B ∈ 𝒲 (ι ⊕ κ) := h.pi (Bool.rec hA hB)

theorem box_mem {U : ι → M.Sub Unit} (hU : ∀ i, U i ∈ 𝒲 Unit) : Sub.box U ∈ 𝒲 ι := h.pi hU

def sublattice (ι : Type) [Fintype ι] : Sublattice (M.Sub ι) :=
  ⟨𝒲 ι, fun _ hA _ hB => h.sup hA hB, fun _ hA _ hB => h.inf hA hB⟩

section Top

variable (top_mem : ⊤ ∈ 𝒲 Unit)
include top_mem

theorem top (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι :=
  Sub.top_pow (M := M) (ι := ι) ▸ h.box_mem fun _ => top_mem

theorem comap_mem (t : Matrix κ ι R) {B : M.Sub κ} (hB : B ∈ 𝒲 κ) : B.comap t ∈ 𝒲 ι :=
  h.infComap (h.top top_mem ι) t hB

theorem finset_inf {I : Type*} (s : Finset I) {A : I → M.Sub ι} (hA : ∀ j ∈ s, A j ∈ 𝒲 ι) :
    s.inf A ∈ 𝒲 ι :=
  Finset.inf_mem (𝒲 ι) (h.top top_mem ι) (fun _ hB _ hC => h.inf hB hC) s A hA

end Top

end SubspaceFamily.IsClosedUnderMatrices

section Words

variable {T : Type*} (U : T → M.Sub Unit)

theorem mem_definableFrom (a : T) : U a ∈ definableFrom U Unit := by
  simp +contextual [definableFrom]

open SubspaceFamily.IsClosedUnderMatrices in
theorem isClosedUnderMatrices_definableFrom : (definableFrom U).IsClosedUnderMatrices := by
  constructor <;> simp +contextual [definableFrom, bot, mapSup, infComap]

variable {U} in
theorem definableFrom_subset {𝒲 : M.SubspaceFamily} (h : 𝒲.IsClosedUnderMatrices)
    (mem : ∀ a, U a ∈ 𝒲 Unit) : definableFrom U ι ⊆ 𝒲 ι :=
  (sInf_le (And.intro h mem) : definableFrom U ≤ 𝒲) ι _

end Words

open Matrix in
structure PositivePrimitiveFormula (R : Type) [CommRing R] (T : Type*) (ι : Type) where
  {Var : Type}
  {Eqn : Type}
  [fintypeVar : Fintype Var]
  [fintypeEqn : Fintype Eqn]
  label : Var → T
  eqn : Matrix Eqn Var R
  out : Matrix ι Var R
  onto : ∀ e y, ∃ x, eqn *ᵥ x = e ∧ out *ᵥ x = y

attribute [instance] PositivePrimitiveFormula.fintypeVar PositivePrimitiveFormula.fintypeEqn

namespace PositivePrimitiveFormula

open Matrix

variable {T : Type*} (w : PositivePrimitiveFormula R T ι) (t : Matrix κ ι R) (w' : PositivePrimitiveFormula R T κ)

abbrev box [DecidableEq ι] (a : ι → T) : PositivePrimitiveFormula R T ι where
  Eqn := Empty
  label := a
  eqn := 0
  out := 1
  onto := by simp [funext_iff (α := Empty)]

omit [Fintype ι] in
abbrev relabel (f : T → T) : PositivePrimitiveFormula R T ι := { w with label := f ∘ w.label }

abbrev rows : Matrix (w.Eqn ⊕ ι) w.Var R := w.eqn.fromRows w.out

omit [Fintype κ] in
theorem exists_eq (e e' z y) : ∃ x x', ((w.eqn *ᵥ x = e ∧ w'.eqn *ᵥ x' = e') ∧
    (t * w.out) *ᵥ x + w'.out *ᵥ x' = z) ∧ w.out *ᵥ x = y := by
  obtain ⟨x, rfl, rfl⟩ := w.onto e y
  obtain ⟨x', rfl, eq⟩ := w'.onto e' (z - (t * w.out) *ᵥ x)
  exact ⟨x, x', by simp [eq]⟩

attribute [local simp] Sum.forall_fun_iff_forall_elim Sum.exists_fun_iff_exists_elim Sum.elim_eq_iff
  fromBlocks_mulVec

abbrev mapSup : PositivePrimitiveFormula R T κ where
  label := Sum.elim w.label w'.label
  eqn := fromBlocks w.eqn 0 0 w'.eqn
  out := fromCols (t * w.out) w'.out
  onto := by simpa using fun e e' z => (w.exists_eq t w' e e' z 0).imp fun _ => .imp fun _ h => h.1

abbrev infComap : PositivePrimitiveFormula R T ι where
  label := Sum.elim w.label w'.label
  eqn := (w.mapSup t w').rows
  out := fromCols w.out 0
  onto := by simpa using w.exists_eq t w'

variable {S : Type} [CommRing S] (σ : R →+* S) {N : RankModule S} (U : T → N.Sub Unit)

noncomputable def eval : N.Sub ι :=
  ((Sub.box fun j => U (w.label j)).infKer (w.eqn.map σ)).map (w.out.map σ)

theorem mem_eval {y} : y ∈ w.eval σ U ↔
    ∃ x, (∀ j, x j ∈ (U (w.label j)).toSubmodule) ∧
      (w.eqn.map σ).onTuples _ x = 0 ∧ (w.out.map σ).onTuples _ x = y := by
  simp only [eval, Sub.mem_map, Sub.mem_infKer, Sub.mem_box, and_assoc]

theorem eval_box [DecidableEq ι] (a : ι → T) : (box a).eval σ U = Sub.box fun i => U (a i) := by
  simp [eval, Sub.infKer]

attribute [local simp] mem_eval onTuples_fromBlocks onTuples_fromCols onTuples_fromRows onTuples_mul
  Sum.elim_eq_zero_iff fromRows_map fromCols_map fromBlocks_map

theorem eval_mapSup : (w.mapSup t w').eval σ U = (w.eval σ U).mapSup (t.map σ) (w'.eval σ U) := by
  ext y
  simp [Sub.mem_mapSup]
  grind

theorem eval_infComap :
    (w.infComap t w').eval σ U = (w.eval σ U).infComap (t.map σ) (w'.eval σ U) := by
  ext y
  rw [Sub.mem_infComap, ← neg_mem_iff (H := w'.eval σ U)]
  simp [add_eq_zero_iff_eq_neg', -neg_mem_iff]
  grind

theorem exists_eval_eq {K : Type} [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]
    {N : RankModule K} {U : T → N.Sub Unit} (bot : ⊥ ∈ Set.range U) {A : N.Sub ι}
    (definable : A ∈ definableFrom U ι) : ∃ w : PositivePrimitiveFormula R T ι, w.eval (algebraMap R K) U = A := by
  classical
  let values : N.SubspaceFamily := fun ι _ =>
    Set.range fun w : PositivePrimitiveFormula R T ι => w.eval (algebraMap R K) U
  have generator (a) : U a ∈ values Unit := ⟨box fun _ => a, by simp [eval_box]⟩
  have zero (ι) [Fintype ι] : ⊥ ∈ values ι := by
    obtain ⟨a, eq⟩ := bot
    exact ⟨box fun _ => a, by simpa only [eval_box, eq] using! Sub.bot_pow (ι := ι)⟩
  have stable {ι κ} [Fintype ι] [Fintype κ] {A} (hA : A ∈ values ι) (t) {B} (hB : B ∈ values κ) :
      A.mapSup t B ∈ values κ ∧ A.infComap t B ∈ values ι := by
    obtain ⟨w, rfl⟩ := hA
    obtain ⟨w', rfl⟩ := hB
    obtain ⟨c, s, ne, eq⟩ := t.exists_mapAlgebraMap_eq_algebraMap_smul (O := R)
    have unit : IsUnit (algebraMap R K c) := by simpa using ne
    rw [← Sub.mapSup_smul_of_isUnit unit, ← Sub.infComap_smul_of_isUnit unit, ← eq]
    exact ⟨⟨_, w.eval_mapSup s w' ..⟩, _, w.eval_infComap s w' ..⟩
  exact definableFrom_subset (𝒲 := values)
    ⟨zero, fun hA t _ hB => (stable hA t hB).1, fun hA t _ hB => (stable hA t hB).2⟩
    generator definable

end PositivePrimitiveFormula

end ValuedModule
