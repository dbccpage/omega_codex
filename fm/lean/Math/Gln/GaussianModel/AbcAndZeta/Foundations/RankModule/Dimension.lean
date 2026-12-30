import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Continuity

open Filter Topology ValuedModule MetricLattice

namespace RankModule

variable {R : Type} [CommRing R] {M N : RankModule R} {ι κ μ J : Type}
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype J] {A B : M.Sub ι}

theorem dim_nonneg (A : M.Sub ι) : 0 ≤ dim A := CompleteMetricLattice.val_nonneg A

@[gcongr] theorem dim_mono (h : A ≤ B) : dim A ≤ dim B := val_mono h

theorem eq_of_le_of_dim_le (h : A ≤ B) (h' : dim B ≤ dim A) : A = B := eq_of_le_of_val_le h h'

theorem dim_top : dim (⊤ : M.Sub ι) = Fintype.card ι := M.val_top ι

variable (M) in
theorem val_top_unit : val (⊤ : M.Sub Unit) = 1 := dim_top.trans (by simp)

theorem dim_pi {τ : J → Type} [∀ j, Fintype (τ j)] (e : (Σ j, τ j) ≃ ι) (A : ∀ j, M.Sub (τ j)) :
    dim (Sub.pi e A) = ∑ j, dim (A j) := by
  apply le_antisymm
  · simpa [relVal, val_eq_dim, dim_bot] using relVal_pi_le e A fun _ => ⊥
  · simpa [relVal, val_eq_dim, dim_top, ← Fintype.card_congr e, sub_add] using
      relVal_pi_le e (fun _ => ⊤) A

theorem dim_box (U : ι → M.Sub Unit) : dim (Sub.box U) = ∑ i, dim (U i) := dim_pi _ U

theorem dim_pow (U : M.Sub Unit) : dim (U.pow ι) = Fintype.card ι * dim U := by
  simp [Sub.pow, dim_box]

theorem dim_of_isEmpty [IsEmpty ι] (A : M.Sub ι) : dim A = 0 := by
  rw [Subsingleton.elim A ⊥, dim_bot]

@[simp] theorem latticeMass : CompleteMetricLattice.mass (M.Sub ι) = Fintype.card ι := dim_top

theorem dim_infComap (A : M.Sub ι) (t : Matrix κ ι R) (C : M.Sub κ) :
    dim (A.infComap t C) = dim A + dim C - dim (A.map t ⊔ C) :=
  eq_sub_of_add_eq' (A.mapSup_eq t C ▸ val_mapSup_add_val_infComap A t C)

theorem dim_map_add_dim_infKer (t : Matrix κ ι R) (A : M.Sub ι) :
    dim (A.map t) + dim (A.infKer t) = dim A := by
  simp [Sub.infKer, dim_infComap, dim_bot]

theorem dist_map_le (t : Matrix κ ι R) (A B : M.Sub ι) : dist (A.map t) (B.map t) ≤ dist A B := by
  have contracts : dist (A.map t) (B.map t) + dist (A.infKer t) (B.infKer t) ≤
      dist A B + dist (⊥ : M.Sub κ) ⊥ := Premodule.dist_mapSup_add_dist_infComap_le
  simpa using le_of_add_le_of_nonneg_left contracts dist_nonneg

theorem dim_le_sum_of_last_nonzero_mem {α : Type} [LinearOrder α] (g : J → α)
    (t : J → Matrix Unit ι R) {V : J → M.Sub Unit}
    (last : ∀ x ∈ A, ∀ j, (∀ k, g j < g k → (t k).onTuples M.Carrier x () = 0) →
      (t j).onTuples M.Carrier x () ∈ (V j).toSubmodule)
    (zero : ∀ x ∈ A, (∀ j, (t j).onTuples M.Carrier x () = 0) → x = 0) :
    dim A ≤ ∑ j, dim (V j) := by
  have cost : relVal A ⊥ ≤ ∑ j, relVal (V j) ⊥ :=
    relVal_le_sum _ g t (by simpa [funext_iff, Unique.forall_iff] using! last)
      (by simpa [funext_iff, Unique.forall_iff] using zero)
  simpa [relVal, val_eq_dim, dim_bot] using cost

theorem dim_map_of_infKer_eq_bot {t : Matrix κ ι R} (h : A.infKer t = ⊥) :
    dim (A.map t) = dim A := by
  rw [← dim_map_add_dim_infKer t A, h, dim_bot, add_zero]

theorem dim_map_infKer (A : M.Sub ι) (k : Matrix μ ι R) (p : Matrix κ ι R) :
    dim ((A.infKer k).map p) = dim (A.map (k.fromRows p)) - dim (A.map k) := by
  have kernel : A.infKer (k.fromRows p) = (A.infKer k).infKer p := by
    simp [Sub.ext_iff, Matrix.onTuples_fromRows, Sum.elim_eq_zero_iff, and_assoc]
  linarith [kernel ▸ dim_map_add_dim_infKer (k.fromRows p) A, dim_map_add_dim_infKer k A,
    dim_map_add_dim_infKer p (A.infKer k)]

theorem dim_comap_of_isUnit [DecidableEq ι] {g : Matrix ι ι R} (hg : IsUnit g) (A : M.Sub ι) :
    dim (A.comap g) = dim A := by
  obtain ⟨_, right_inverse⟩ := hg.exists_right_inv
  simp [Sub.comap, dim_infComap, Sub.map_top_of_mul_eq_one right_inverse]

section Suprema

theorem mem_iInf {I : Type*} [Finite I] {A : I → M.Sub ι} {x} : x ∈ ⨅ j, A j ↔ ∀ j, x ∈ A j := by
  have := Fintype.ofFinite I
  simpa [Finset.inf_univ_eq_iInf] using Sub.mem_finset_inf (s := .univ) (A := A) (x := x)

theorem relVal_iInf_comap_le {τ : J → Type} [∀ j, Fintype (τ j)] {t : ∀ j, Matrix (τ j) ι R}
    {B C : ∀ j, M.Sub (τ j)} (maps : ∀ j, A.map (t j) ≤ C j) (le : ∀ j, B j ≤ C j) :
    relVal A (⨅ j, (B j).comap (t j)) ≤ ∑ j, (dim (C j) - dim (B j)) := by
  simp only [← val_eq_dim, ← relVal_of_ge (le _)]
  exact relVal_le_sum _ (fun _ => 0) t (fun x hx j _ _ => maps j (Sub.mem_map_of_mem hx))
    (by simp [mem_iInf])

end Suprema

end RankModule

open RankModule

variable {R : Type} [CommRing R] {M N : RankModule R} {ι κ : Type} [Fintype ι] [Fintype κ]

namespace ValuedModule.Reduction

variable {O k : Type} [CommRing O] [CommRing k] [Algebra O R] {σ : O →+* k} {N : RankModule k}
  (r : M.Reduction σ N)

theorem dim_app (A : M.Sub ι) : dim (r.app A) = dim A := by
  have low : dim (r.app A) - dim (r.app ⊥) = dim A - dim ⊥ := r.val_sub A ⊥
  have high : dim (r.app A) - dim (r.app ⊤) = dim A - dim ⊤ := r.val_sub A ⊤
  have le : dim (r.app ⊤) ≤ dim (⊤ : N.Sub ι) := dim_mono le_top
  simp only [dim_bot, dim_top] at low high le
  linarith [dim_nonneg (r.app (⊥ : M.Sub ι))]

@[simp] theorem app_bot : r.app (⊥ : M.Sub ι) = ⊥ :=
  CompleteMetricLattice.eq_bot_of_val_nonpos ((r.dim_app ⊥).trans dim_bot).le

@[simp] theorem app_top : r.app (⊤ : M.Sub ι) = ⊤ :=
  eq_of_le_of_dim_le le_top (by rw [dim_app, dim_top, dim_top])

theorem app_comap_le (t : Matrix κ ι O) (B : M.Sub κ) :
    r.app (B.comap (t.mapAlgebraMap R)) ≤ (r.app B).comap (t.map σ) :=
  (r.isLax.le_infComap ⊤ t B).trans (Sub.infComap_mono le_top le_rfl)

theorem map_app_le (t : Matrix κ ι O) (A : M.Sub ι) :
    (r.app A).map (t.map σ) ≤ r.app (A.map (t.mapAlgebraMap R)) :=
  (Sub.mapSup_mono le_rfl bot_le).trans (r.isLax.mapSup_le A t ⊥)

end ValuedModule.Reduction

namespace ValuedModule.Hom

variable (φ : M.Hom N)

theorem app_map (t : Matrix κ ι R) (A : M.Sub ι) : φ.app (A.map t) = (φ.app A).map t := by
  simpa [Sub.mapSup_eq] using φ.app_mapSup A t ⊥

theorem app_infKer (A : M.Sub ι) (t : Matrix κ ι R) : φ.app (A.infKer t) = (φ.app A).infKer t := by
  rw [Sub.infKer, φ.app_infComap, φ.app_bot, Sub.infKer]

theorem app_span (v : Matrix κ ι R) (U : ι → M.Sub Unit) :
    φ.app (Sub.span v U) = Sub.span v fun i => φ.app (U i) := by
  simp only [Sub.span, app_map, φ.app_box]

theorem app_eval {O T : Type} [CommRing O] (σ : O →+* R) (w : PositivePrimitiveFormula O T ι)
    (U : T → M.Sub Unit) : φ.app (w.eval σ U) = w.eval σ fun a => φ.app (U a) := by
  simp only [PositivePrimitiveFormula.eval, app_map, app_infKer, φ.app_box]

open SubspaceFamily

theorem isClosedUnderMatrices_image {𝒲 : M.SubspaceFamily} (h : 𝒲.IsClosedUnderMatrices) :
    IsClosedUnderMatrices fun ι _ => φ.app '' 𝒲 ι := by
  refine ⟨fun _ _ => ⟨_, h.bot _, φ.app_bot⟩, ?_, ?_⟩
  all_goals
    rintro _ _ _ _ _ ⟨A, hA, rfl⟩ t _ ⟨B, hB, rfl⟩
    simp only [← app_mapSup, ← app_infComap, Set.mem_image_of_mem, h.mapSup, h.infComap, hA, hB]

theorem isClosedUnderMatrices_preimage {𝒲 : N.SubspaceFamily} (h : 𝒲.IsClosedUnderMatrices) :
    IsClosedUnderMatrices fun ι _ => φ.app ⁻¹' 𝒲 ι := by
  constructor <;> simp +contextual [app_mapSup, app_infComap, h.bot, h.mapSup, h.infComap]

end ValuedModule.Hom
