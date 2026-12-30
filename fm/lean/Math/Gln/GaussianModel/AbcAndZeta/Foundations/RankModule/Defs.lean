import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Points

open Matrix

noncomputable section

namespace ValuedModule

variable {R : Type} [CommRing R] (M : ValuedModule R)
  {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

@[implicit_reducible] def Sub (ι : Type) [Fintype ι] : Type 1 := M.Obj ι

variable {M}

theorem points_injective : Function.Injective (α := M.Sub ι) points := fun A B eq => by
  classical
  have le {A B : M.Sub ι} (eq : points A = points B) : 1 ∈ M.hom A B := by
    simp [mem_hom_iff_mapsTo_points, eq]
  exact M.eq_of_val_le (le eq) (M.val_mono (le eq.symm))

instance : SetLike (M.Sub ι) (ι → M.Carrier) where
  coe A := points A
  coe_injective := SetLike.coe_injective.comp points_injective

instance : Nonempty (M.Sub ι) := M.nonempty ι

namespace Sub

def mapSup (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub κ := M.mapSup A t B

def infComap (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub ι := M.infComap A t B

def hom (A : M.Sub ι) (B : M.Sub κ) : Submodule R (Matrix κ ι R) :=
  (M.hom A B).copy
    {t | ∀ x ∈ A, t.onTuples M.Carrier x ∈ B} (Set.ext fun _ => mem_hom_iff_mapsTo_points.symm)

section

variable {A : M.Sub ι} {B : M.Sub κ} {t : Matrix κ ι R}

theorem mem_mapSup {y} : y ∈ A.mapSup t B ↔ ∃ x ∈ A, ∃ z ∈ B, t.onTuples M.Carrier x + z = y :=
  mem_points_mapSup

@[simp] theorem mem_infComap {x} : x ∈ A.infComap t B ↔ x ∈ A ∧ t.onTuples M.Carrier x ∈ B :=
  mem_points_infComap

end

open Classical in
instance : Lattice (M.Sub ι) :=
  let _ := PartialOrder.lift _ (points_injective (M := M) (ι := ι))
  let _ : Max (M.Sub ι) := ⟨(mapSup · 1 ·)⟩
  let _ : Min (M.Sub ι) := ⟨(infComap · 1 ·)⟩
  points_injective.lattice _ .rfl .rfl
    (fun _ _ => Submodule.ext fun _ => mem_points_mapSup.trans (by simp [Submodule.mem_sup]))
    fun _ _ => Submodule.ext fun _ => mem_points_infComap.trans (by simp)

variable {μ : J → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ ι) (A : ∀ j, M.Sub (μ j))

open Classical in
theorem exists_pi : ∃ P : M.Sub ι, ∀ j,
    (1 : Matrix ι ι R).submatrix id (e ∘ .mk j) ∈ (A j).hom P ∧
      selectionMatrix R (e ∘ .mk j) ∈ P.hom (A j) := by
  simp only [hom, Submodule.copy_eq]
  refine Premodule.exists_factorization_of_mul_mem_hom fun j k => ?_
  suffices (1 : Matrix ι ι R).submatrix (e ∘ .mk k) (e ∘ .mk j) ∈ M.hom (A j) (A k) by
    simpa [selectionMatrix_mul]
  obtain rfl | ne := eq_or_ne k j
  · rw [submatrix_one _ (e.injective.comp sigma_mk_injective)]
    exact M.one_mem _
  · have zero : (1 : Matrix ι ι R).submatrix (e ∘ .mk k) (e ∘ .mk j) = 0 := by
      simp [← Matrix.ext_iff, ne]
    simp [zero]

def pi : M.Sub ι := (exists_pi e A).choose

def directSum (A : M.Sub ι) (B : M.Sub κ) : M.Sub (ι ⊕ κ) :=
  pi (Equiv.sumEquivSigmaBool ι κ).symm (Bool.rec A B)

def box (U : ι → M.Sub Unit) : M.Sub ι := pi (.sigmaPUnit ι) U

def pow (U : M.Sub Unit) (ι : Type) [Fintype ι] : M.Sub ι := box fun _ => U

def toSubmodule (U : M.Sub Unit) : Submodule R M.Carrier :=
  (points U).comap (LinearMap.pi fun _ => LinearMap.id)

end Sub

open Classical in
instance : MetricLattice (M.Sub ι) where
  __ := M.pseudoMetricSpace
  val := M.val
  val_sup_add_val_inf A B := M.modular A 1 B
  dist_eq A B := by linarith! [M.dist_def A B, M.modular A 1 B]
  eq_of_dist_eq_zero {A B} zero := by
    obtain ⟨le, le'⟩ := M.mem_mapSup_self A 1 B
    refine (M.eq_of_val_le le ?_).trans (M.eq_of_val_le le' ?_).symm
    all_goals linarith! [M.dist_def A B, M.val_mono le, M.val_mono le']

open MetricLattice in
theorem val_mapSup_add_val_infComap (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) :
    val (A.mapSup t B) + val (A.infComap t B) = val A + val B := M.modular A t B

structure _root_.RankModule (R : Type) [CommRing R] extends ValuedModule R where
  [boundedOrder : ∀ ι [Fintype ι], BoundedOrder (toValuedModule.Sub ι)]
  [completeSpace : ∀ ι [Fintype ι], CompleteSpace (toValuedModule.Sub ι)]
  valuation_bot : ∀ ι [Fintype ι], MetricLattice.val (⊥ : toValuedModule.Sub ι) = 0
  val_top : ∀ ι [Fintype ι], MetricLattice.val (⊤ : toValuedModule.Sub ι) = Fintype.card ι

attribute [instance] RankModule.boundedOrder RankModule.completeSpace

instance : CoeOut (RankModule R) (ValuedModule R) := ⟨RankModule.toValuedModule⟩

instance (M : RankModule R) : CompleteMetricLattice (M.Sub ι) := .ofBounded _ (M.valuation_bot ι)

namespace Sub

variable [∀ ι [Fintype ι], BoundedOrder (M.Sub ι)]

def map (t : Matrix κ ι R) (A : M.Sub ι) : M.Sub κ := A.mapSup t ⊥

def infKer (A : M.Sub ι) (t : Matrix κ ι R) : M.Sub ι := A.infComap t ⊥

def comap (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub ι := infComap ⊤ t B

def span (v : Matrix κ ι R) (U : ι → M.Sub Unit) : M.Sub κ := (box U).map v

end Sub

variable (M) in
abbrev SubspaceFamily : Type 1 := ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)

variable {M : RankModule R}

structure SubspaceFamily.IsClosedUnderMatrices (𝒲 : M.SubspaceFamily) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ 𝒲 ι
  mapSup : ∀ {ι κ} [Fintype ι] [Fintype κ] {A}, A ∈ 𝒲 ι → ∀ t {B}, B ∈ 𝒲 κ → A.mapSup t B ∈ 𝒲 κ
  infComap : ∀ {ι κ} [Fintype ι] [Fintype κ] {A}, A ∈ 𝒲 ι → ∀ t {B}, B ∈ 𝒲 κ → A.infComap t B ∈ 𝒲 ι

def definableFrom {T : Type*} (U : T → M.Sub Unit) : M.SubspaceFamily :=
  sInf {𝒲 | 𝒲.IsClosedUnderMatrices ∧ ∀ a, U a ∈ 𝒲 Unit}

end ValuedModule
