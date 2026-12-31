import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Basic.DegreeFamilies

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {O ι κ ρ μ : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype μ]
  {P : PlaceModule O}

theorem mem_img {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) {A : P.Sub κ} {y} :
    y ∈ img v A ↔ ∃ x ∈ A, v.onTuples _ x = y := by
  classical
  have h : ∃ s : Matrix κ ρ O, v * s = 1 := mulVec_surjective_iff_exists_right_inverse.1 hv
  rw [img, dite_eq_left h, Sub.mem_mapSup]
  refine ⟨?_, fun ⟨x, hx, eq⟩ => ⟨x, hx, 0, zero_mem _, by rw [add_zero, eq]⟩⟩
  rintro ⟨x, hx, z, hz, rfl⟩
  refine ⟨_, add_mem hx (Sub.mem_infComap.1 hz).2, ?_⟩
  rw [map_add, ← onTuples_mul, h.choose_spec, onTuples_one]

theorem img_le_iff {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) {A : P.Sub κ} {B : P.Sub ρ} :
    img v A ≤ B ↔ v ∈ A.hom B := by
  simp only [Sub.le_def, mem_img hv, Sub.mem_hom]
  exact ⟨fun h x hx => h _ ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, eq⟩ => eq ▸ h x hx⟩

theorem img_mono (v : Matrix ρ κ O) {A A' : P.Sub κ} (h : A ≤ A') : img v A ≤ img v A' := by
  rw [img, img]
  split_ifs
  · exact Sub.mapSup_mono h (Sub.infComap_mono le_rfl h)
  · exact le_rfl

theorem img_sup {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) (A : P.Sub κ) (B : P.Sub ρ) :
    img v A ⊔ B = A.mapSup v B :=
  eq_of_forall_ge_iff fun _ => by rw [sup_le_iff, img_le_iff hv, Sub.mapSup_le_iff]

theorem img_one [DecidableEq κ] (A : P.Sub κ) : img (1 : Matrix κ κ O) A = A :=
  eq_of_forall_ge_iff fun _ => by
    rw [img_le_iff fun y => ⟨y, one_mulVec y⟩, Sub.one_mem_hom_iff_le]

theorem img_mul {u : Matrix μ ρ O} {v : Matrix ρ κ O} (hu : u.mulVec.Surjective)
    (hv : v.mulVec.Surjective) (A : P.Sub κ) : img (u * v) A = img u (img v A) := by
  have huv : (u * v).mulVec.Surjective := fun y => by
    obtain ⟨z, rfl⟩ := hu y
    obtain ⟨x, rfl⟩ := hv z
    exact ⟨x, (mulVec_mulVec ..).symm⟩
  ext y
  simp only [mem_img huv, mem_img hu, mem_img hv, onTuples_mul]
  exact ⟨fun ⟨x, hx, eq⟩ => ⟨_, ⟨x, hx, rfl⟩, eq⟩, fun ⟨_, ⟨x, hx, eq'⟩, eq⟩ => ⟨x, hx, eq' ▸ eq⟩⟩

theorem img_pow {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) (U : P.Sub Unit) :
    img v (U.pow κ) = U.pow ρ := by
  classical
  obtain ⟨s, hs⟩ := mulVec_surjective_iff_exists_right_inverse.1 hv
  refine ((img_le_iff hv).2 (Sub.mem_pow_hom_pow v U)).antisymm (Sub.le_def.2 fun y hy => ?_)
  exact (mem_img hv).2 ⟨_, Sub.mem_pow_hom_pow s U y hy, by rw [← onTuples_mul, hs, onTuples_one]⟩

theorem img_ball {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) (φ : ℝ) :
    img v (P.ball φ κ) = P.ball φ ρ := by
  rw [ball_eq_box (ι := κ), ball_eq_box (ι := ρ)]
  exact img_pow hv _

theorem relVal_img_le (v : Matrix ρ κ O) (A A' : P.Sub κ) :
    relVal (img v A) (img v A') ≤ relVal A A' := by
  classical
  by_cases hv : v.mulVec.Surjective
  · have le : A ⊓ A' ≤ A.infComap v (img v A') := Sub.le_infComap_iff.2
      ⟨inf_le_left, Sub.hom_mono inf_le_right le_rfl ((img_le_iff hv).1 le_rfl)⟩
    rw [relVal_eq_val_sup_sub, img_sup hv, relVal]
    linarith [val_mono le, val_mapSup_add_val_infComap A v (img v A')]
  · have h : ¬∃ s : Matrix κ ρ O, v * s = 1 := mt mulVec_surjective_iff_exists_right_inverse.2 hv
    rw [img, img, dite_eq_right h, dite_eq_right h, relVal_eq_zero_iff.2 le_rfl]
    exact relVal_nonneg ..

theorem dist_img_le (v : Matrix ρ κ O) (A A' : P.Sub κ) :
    dist (img v A) (img v A') ≤ dist A A' := by
  rw [dist_eq_relVal_add_relVal, dist_eq_relVal_add_relVal]
  exact add_le_add (relVal_img_le ..) (relVal_img_le ..)

theorem val_img_of_card_eq {l : Matrix ρ κ O} (hl : l.mulVec.Surjective) (eq : card ρ = card κ)
    (A : P.Sub κ) : val (img l A) = val A := by
  classical
  obtain ⟨s, hs⟩ := mulVec_surjective_iff_exists_right_inverse.1 hl
  have hs' : s * l = 1 := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq eq)).1 hs
  have onto : s.mulVec.Surjective := mulVec_surjective_iff_exists_right_inverse.2 ⟨l, hs'⟩
  have same (X Y : P.Sub κ) : relVal (img l X) (img l Y) = relVal X Y := by
    refine (relVal_img_le ..).antisymm ?_
    have := relVal_img_le s (img l X) (img l Y)
    rwa [← img_mul onto hl, ← img_mul onto hl, hs', img_one, img_one] at this
  have left := val_sub_val (img l A) (img l (P.ball 0 κ))
  rw [same, same, ← val_sub_val, img_ball hl, val_ball, val_ball] at left
  linarith

theorem app_img {G : Type} [Monoid G] (a : P.Action G) (g : G) (v : Matrix ρ κ O) (A : P.Sub κ) :
    (a.hom g).app (img v A) = img v ((a.hom g).app A) := by
  rw [img, img]
  split_ifs
  · rw [Hom.app_mapSup, Hom.app_infComap, a.app_ball]
  · exact a.app_ball ..

theorem val_pi_sub_val_pi_single {M : ValuedModule O} {J : Type} [Fintype J] {τ : J → Type}
    [∀ j, Fintype (τ j)] (e : (Σ j, τ j) ≃ ι) {A B : ∀ j, M.Sub (τ j)} (j : J)
    (eq : ∀ k, k ≠ j → B k = A k) (le : B j ≤ A j) :
    val (Sub.pi e A) - val (Sub.pi e B) = val (A j) - val (B j) := by
  classical
  let t := selectionMatrix O (e ∘ .mk j)
  obtain ⟨inclusion, projection⟩ := Sub.eq_pi_iff.1 (refl (Sub.pi e A)) j
  have image : (Sub.pi e A).mapSup t (B j) = A j := by
    refine (Sub.mapSup_le_iff.2 ⟨projection, le⟩).antisymm (Sub.one_mem_hom_iff_le.1 ?_)
    have := Sub.mul_mem_hom (Sub.mem_hom_mapSup (Sub.pi e A) t (B j)) inclusion
    rwa [selectionMatrix_mul, submatrix_submatrix, Function.id_comp, Function.comp_id,
      submatrix_one _ (e.injective.comp sigma_mk_injective)] at this
  have kernel : (Sub.pi e A).infComap t (B j) = Sub.pi e B := by
    ext x
    rw [Sub.mem_infComap, Sub.mem_pi, Sub.mem_pi, onTuples_selectionMatrix]
    refine ⟨fun h k => ?_, fun h => ⟨fun k => ?_, h j⟩⟩ <;> obtain rfl | ne := eq_or_ne k j
    · exact h.2
    · exact eq k ne ▸ h.1 k
    · exact Sub.le_def.1 le _ (h k)
    · exact eq k ne ▸ h k
  have := val_mapSup_add_val_infComap (Sub.pi e A) t (B j)
  rw [image, kernel] at this
  linarith

theorem val_pi_sub_val_pi {M : ValuedModule O} {J : Type} [Fintype J] {τ : J → Type}
    [∀ j, Fintype (τ j)] (e : (Σ j, τ j) ≃ ι) {A B : ∀ j, M.Sub (τ j)} (le : ∀ j, B j ≤ A j) :
    val (Sub.pi e A) - val (Sub.pi e B) = ∑ j, (val (A j) - val (B j)) := by
  classical
  have key (s : Finset J) : val (Sub.pi e A) - val (Sub.pi e fun j => if j ∈ s then B j else A j) =
      ∑ j ∈ s, (val (A j) - val (B j)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s notMem ih =>
      have step := val_pi_sub_val_pi_single e (A := fun k => if k ∈ s then B k else A k)
        (B := fun k => if k ∈ insert j s then B k else A k) j
        (fun k ne => by simp [ne]) (by simp [notMem, le])
      simp only [notMem, Finset.mem_insert_self, ite_true, ite_false] at step
      rw [Finset.sum_insert notMem]
      linarith
  simpa using key .univ

theorem val_pi {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] (e : (Σ j, τ j) ≃ ι)
    (A : ∀ j, P.Sub (τ j)) : val (Sub.pi e A) = ∑ j, val (A j) := by
  have balls : (Sub.pi e fun j => P.ball 0 (τ j)) = P.ball 0 ι := by
    ext x
    rw [ball_eq_box (ι := ι), Sub.mem_pi, Sub.mem_box, e.surjective.forall, Sigma.forall]
    refine forall_congr' fun j => ?_
    rw [ball_eq_box (ι := τ j), Sub.mem_box]
    rfl
  have left := val_pi_sub_val_pi e (A := A) (B := fun j => A j ⊓ P.ball 0 _) fun _ => inf_le_left
  have right := val_pi_sub_val_pi e (A := fun j => P.ball 0 (τ j))
    (B := fun j => A j ⊓ P.ball 0 _) fun _ => inf_le_right
  simp only [balls, val_ball, Finset.sum_sub_distrib, zero_mul, neg_zero,
    Finset.sum_const_zero] at left right
  linarith

theorem val_pow (U : P.Sub Unit) : val (U.pow ι) = card ι * val U :=
  (val_pi ..).trans (by simp)

theorem val_colPi (E : κ → P.Sub ι) : val (colPi E) = ∑ j, val (E j) := val_pi ..

theorem val_cols (Z : P.Sub ι) : val (cols κ Z) = card κ * val Z :=
  (val_pi ..).trans (by simp)

theorem val_rows (Y : P.Sub κ) : val (rows ι Y) = card ι * val Y :=
  (val_pi ..).trans (by simp)

theorem exists_sum_lattice (e : ι ⊕ κ ≃ μ) (A : P.Sub ι) (B : P.Sub κ) : ∃ D : P.Sub μ,
    (∀ z, z ∈ D ↔ z ∘ e ∘ Sum.inl ∈ A ∧ z ∘ e ∘ Sum.inr ∈ B) ∧ val D = val A + val B :=
  ⟨Sub.pi ((Equiv.sumEquivSigmaBool ι κ).symm.trans e) (Bool.rec A B),
    fun _ => Sub.mem_pi.trans Bool.forall_bool,
    (val_pi ..).trans ((Fintype.sum_bool _).trans (add_comm ..))⟩

theorem val_add_val_le (e : ι ⊕ κ ≃ μ) {A : P.Sub ι} {B : P.Sub κ} {C : P.Sub μ}
    (hA : ∀ x ∈ A, Sum.elim x 0 ∘ e.symm ∈ C) (hB : ∀ y ∈ B, ∃ z ∈ C, z ∘ e ∘ Sum.inr = y) :
    val A + val B ≤ val C := by
  classical
  let pr : Matrix κ μ O := selectionMatrix O (e ∘ Sum.inr)
  let inr : Matrix (ι ⊕ κ) κ O := fromRows (0 : Matrix ι κ O) (1 : Matrix κ κ O)
  let inc : Matrix μ κ O := inr.submatrix e.symm id
  have inc_eq (y : κ → P.Carrier) :
      inc.onTuples _ y = Sum.elim (0 : ι → P.Carrier) y ∘ e.symm := by
    have : inr.onTuples _ y = Sum.elim (0 : ι → P.Carrier) y :=
      (onTuples_fromRows ..).trans (by rw [onTuples_zero, onTuples_one])
    rw [← this]
    rfl
  let B' := B.infComap inc C
  obtain ⟨D, mem, value⟩ := exists_sum_lattice e A B'
  have upper : B ≤ C.mapSup pr B' := Sub.le_def.2 fun y hy => by
    obtain ⟨z, hz, rfl⟩ := hB y hy
    exact Sub.mem_mapSup.2 ⟨z, hz, 0, zero_mem _, by rw [add_zero, onTuples_selectionMatrix]⟩
  have lower : D ≤ C.infComap pr B' := Sub.le_def.2 fun z hz => by
    obtain ⟨left, right⟩ := (mem z).1 hz
    refine Sub.mem_infComap.2 ⟨?_, by rwa [onTuples_selectionMatrix]⟩
    have second := (Sub.mem_infComap.1 right).2
    rw [inc_eq] at second
    convert add_mem (hA _ left) second using 1
    funext m
    obtain ⟨i | j, rfl⟩ := e.surjective m <;> simp
  linarith [val_mono upper, val_mono lower, val_mapSup_add_val_infComap C pr B']

theorem val_eq_val_add_val (e : ι ⊕ κ ≃ μ) {A : P.Sub ι} {B : P.Sub κ} {C : P.Sub μ}
    (h : ∀ z, z ∈ C ↔ z ∘ e ∘ Sum.inl ∈ A ∧ z ∘ e ∘ Sum.inr ∈ B) : val C = val A + val B := by
  obtain ⟨D, mem, value⟩ := exists_sum_lattice e A B
  rw [← value, Sub.ext (A := C) (A' := D) fun z => (h z).trans (mem z).symm]

end ExactProducts
