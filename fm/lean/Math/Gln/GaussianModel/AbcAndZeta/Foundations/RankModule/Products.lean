import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Operations

namespace ValuedModule.Sub

open Matrix

variable {R : Type} [CommRing R] {M : ValuedModule R} {ι κ μ ν J : Type}
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype J]
  {A A' : M.Sub ι} {B B' : M.Sub κ} {U V : M.Sub Unit}

attribute [local simp] mem_hom mem_mapSup mem_map mem_sup onTuples_smul
  onTuples_fromCols onTuples_fromRows
  onTuples_fromBlocks Sum.exists_fun_iff_exists_elim Sum.forall_fun_iff_forall_elim Sum.elim_eq_iff
    Sum.elim_eq_zero_iff

section Sum

variable {M : RankModule R} (X : M.Sub μ) (p : Matrix ι μ R) (t : Matrix κ ι R) (Y : M.Sub ν)
  (q : Matrix κ ν R)

theorem map_directSum_mul_fromCols :
    (X.directSum Y).map ((t * p).fromCols q) = (X.map p).mapSup t (Y.map q) := by
  simp [Sub.ext_iff, onTuples_mul, and_assoc]

theorem map_infKer_directSum :
    ((X.directSum Y).infKer ((t * p).fromCols q)).map (p.fromCols 0) =
      (X.map p).infComap t (Y.map q) := by
  ext z
  simp only [mem_map, mem_infComap, mem_infKer, mem_directSum, onTuples_fromCols, onTuples_zero,
    add_zero, onTuples_mul]
  constructor
  · rintro ⟨x, ⟨⟨hx, hy⟩, zero⟩, rfl⟩
    exact ⟨⟨_, hx, rfl⟩, -(x ∘ .inr), neg_mem hy, by simpa using neg_eq_of_add_eq_zero_left zero⟩
  · rintro ⟨⟨x, hx, rfl⟩, y, hy, eq⟩
    exact ⟨Sum.elim x (-y), ⟨⟨hx, neg_mem hy⟩, by simp [eq]⟩, rfl⟩

end Sum

section Pi

variable {τ : J → Type} [∀ j, Fintype (τ j)] {e : (Σ j, τ j) ≃ ι} {S S' : ∀ j, M.Sub (τ j)}

@[gcongr] theorem pi_mono (h : ∀ j, S j ≤ S' j) : pi e S ≤ pi e S' := by
  simp_all [le_def]

theorem pi_inf_pi : pi e S ⊓ pi e S' = pi e fun j => S j ⊓ S' j := by
  simp [Sub.ext_iff, forall_and]

@[simp] theorem pi_bot {M : RankModule R} : pi e (fun _ => ⊥) = (⊥ : M.Sub ι) := by
  simp [Sub.ext_iff, funext_iff, e.surjective.forall, Sigma.forall]

@[simp] theorem pi_top {M : RankModule R} : pi e (fun _ => ⊤) = (⊤ : M.Sub ι) := by
  simp [Sub.ext_iff]

theorem mem_pi_hom {t : Matrix κ ι R} :
    t ∈ (pi e S).hom B ↔ ∀ j, t.submatrix id (e ∘ .mk j) ∈ (S j).hom B := by
  classical
  refine ⟨fun h j => ?_, fun h x hx => ?_⟩
  ·
    let inclusion := (1 : Matrix ι ι R).submatrix id (e ∘ .mk j)
    have includes : inclusion ∈ (S j).hom (pi e S) := ((exists_pi e S).choose_spec j).1
    have block : t.submatrix id (e ∘ .mk j) = t * inclusion := by
      simp [inclusion, ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply]
    rw [block]
    exact mul_mem_hom h includes
  · rw [onTuples_eq_sum_onTuples_submatrix e]
    exact sum_mem fun j _ => h j _ (mem_pi.1 hx j)

theorem eq_pi_iff [DecidableEq ι] {P : M.Sub ι} : P = pi e S ↔ ∀ j,
    (1 : Matrix ι ι R).submatrix id (e ∘ .mk j) ∈ (S j).hom P ∧
      selectionMatrix R (e ∘ .mk j) ∈ P.hom (S j) := by
  rw [forall_and, ← mem_pi_hom, one_mem_hom_iff_le, le_antisymm_iff, and_comm]
  simp [le_def, forall_comm (α := J)]

theorem pi_eq_sup {M : RankModule R} [DecidableEq ι] (S : ∀ j, M.Sub (τ j)) : pi e S =
    Finset.univ.sup fun j => (S j).map ((1 : Matrix ι ι R).submatrix id (e ∘ .mk j)) :=
  eq_of_forall_ge_iff fun _ => by
    simp [← one_mem_hom_iff_le (A := pi e S), mem_pi_hom, map, mapSup_le_iff, -mem_hom]

theorem pi_sup_pi : pi e S ⊔ pi e S' = pi e fun j => S j ⊔ S' j := by
  classical
  refine eq_of_forall_ge_iff fun P => ?_
  have sum (j t) : t ∈ (S j ⊔ S' j).hom P ↔ t ∈ (S j).hom P ∧ t ∈ (S' j).hom P := by
    rw [← mapSup_one, mem_mapSup_hom, Matrix.mul_one]
  simp only [sup_le_iff, ← one_mem_hom_iff_le (A := pi e _), mem_pi_hom, sum, forall_and]

end Pi

section Box

variable {S S' : ι → M.Sub Unit}

@[gcongr] theorem box_mono (h : ∀ i, S i ≤ S' i) : box S ≤ box S' := pi_mono h

theorem box_inf_box (S S' : ι → M.Sub Unit) : box S ⊓ box S' = box fun i => S i ⊓ S' i :=
  pi_inf_pi

theorem box_sup_box (S S' : ι → M.Sub Unit) : box S ⊔ box S' = box fun i => S i ⊔ S' i :=
  pi_sup_pi

@[simp] theorem box_unit (S : Unit → M.Sub Unit) : box S = S () :=
  ext fun _ => mem_box.trans Unique.forall_iff

theorem mem_box_hom {t : Matrix κ ι R} :
    t ∈ (box S).hom B ↔ ∀ i, replicateCol Unit (t · i) ∈ (S i).hom B := mem_pi_hom

@[simp] theorem pow_unit (U : M.Sub Unit) : U.pow Unit = U := box_unit _

theorem mem_pow_hom_pow (t : Matrix κ ι R) (U : M.Sub Unit) : t ∈ (U.pow ι).hom (U.pow κ) :=
  fun _ hx => mem_pow.2 fun _ => onTuples_apply_mem fun i _ => mem_pow.1 hx i

variable {M : RankModule R}

@[simp] theorem bot_pow : (⊥ : M.Sub Unit).pow ι = ⊥ := pi_bot

@[simp] theorem top_pow : (⊤ : M.Sub Unit).pow ι = ⊤ := pi_top

theorem map_pow_le (t : Matrix κ ι R) (U : M.Sub Unit) : (U.pow ι).map t ≤ U.pow κ :=
  map_le_iff_forall_onTuples_mem.2 (mem_pow_hom_pow t U)

end Box

end ValuedModule.Sub
