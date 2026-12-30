import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Pieces.ArrayImages
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Pieces.FormulaLattices

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {O ι κ ρ μ : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype μ]
  {f : LabelledMatrixFun O ProfileWithHeight} (hf : IsConvexDegree f)

section Span

variable {P : PlaceModule O}

theorem mem_img_colPi {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) {E : κ → P.Sub ι} {y} :
    y ∈ img (onRows ι v) (colPi E) ↔ ∃ x : ι × κ → P.Carrier, (∀ j, (x ⟨·, j⟩) ∈ E j) ∧
      ∀ i r, ∑ j, v r j • x (i, j) = y (i, r) := by
  rw [mem_img (onRows_surjective hv)]
  refine exists_congr fun x => and_congr mem_colPi ?_
  rw [funext_iff, Prod.forall]
  refine forall₂_congr fun i r => ?_
  rw [onRows_apply, onTuples_apply]

theorem val_img_colPi_mul_mul_le {κ' ρ' : Type} [Fintype κ'] [Fintype ρ'] (l : Matrix ρ' ρ O)
    {v : Matrix ρ κ O} (θ : Matrix κ κ' O) {E : κ → P.Sub ι} {E' : κ' → P.Sub ι}
    (le : ∀ r j, θ r j ≠ 0 → E' j ≤ E r) (eq : card ρ' = card ρ) (hv : v.mulVec.Surjective)
    (onto : (l * v * θ).mulVec.Surjective) :
    val (img (onRows ι (l * v * θ)) (colPi E')) ≤ val (img (onRows ι v) (colPi E)) := by
  have hl : l.mulVec.Surjective := fun y => (onto y).elim fun x hx =>
    ⟨(v * θ) *ᵥ x, by rw [mulVec_mulVec, ← Matrix.mul_assoc, hx]⟩
  rw [← val_img_of_card_eq (onRows_surjective (ι := ι) hl) (by simp [eq])
    (img (onRows ι v) (colPi E))]
  refine val_mono ((img_le_iff (onRows_surjective onto)).2 ?_)
  rw [onRows_mul, onRows_mul]
  exact Sub.mul_mem_hom (Sub.mul_mem_hom ((img_le_iff (onRows_surjective hl)).1 le_rfl)
    ((img_le_iff (onRows_surjective hv)).1 le_rfl)) (onRows_mem_hom_colPi le)

variable {κ' ρ' : Type} [Fintype κ'] [Fintype ρ'] {v : Matrix ρ κ O} {v' : Matrix ρ' κ' O}

theorem val_img_colPi_add_le (u : Matrix ρ κ' O) (hv : v.mulVec.Surjective)
    (hv' : v'.mulVec.Surjective) (E : κ ⊕ κ' → P.Sub ι) :
    val (img (onRows ι v) (colPi fun j => E (.inl j))) +
        val (img (onRows ι v') (colPi fun j => E (.inr j))) ≤
      val (img (onRows ι (fromBlocks v u 0 v')) (colPi E)) := by
  have onto := mulVec_surjective_fromBlocks_zero₂₁ (u := u) hv hv'
  refine val_add_val_le (Equiv.prodSumDistrib ι ρ ρ').symm (fun y hy => ?_) fun y hy => ?_
  · obtain ⟨x, hx, eq⟩ := (mem_img_colPi hv).1 hy
    refine (mem_img_colPi onto).2 ⟨fun k => Sum.elim (fun j => x (k.1, j)) 0 k.2, ?_, ?_⟩
    · rintro (j | j)
      exacts [hx j, zero_mem (E (.inr j))]
    · rintro i (r | r) <;> simp [eq]
  · obtain ⟨x, hx, eq⟩ := (mem_img_colPi hv').1 hy
    let x' : ι × (κ ⊕ κ') → P.Carrier := fun k => Sum.elim 0 (fun j => x (k.1, j)) k.2
    refine ⟨fun k => ∑ j, fromBlocks v u 0 v' k.2 j • x' (k.1, j),
      (mem_img_colPi onto).2 ⟨x', ?_, fun _ _ => rfl⟩, funext fun ⟨i, r⟩ => ?_⟩
    · rintro (j | j)
      exacts [zero_mem (E (.inl j)), hx j]
    · simp [x', eq]

theorem val_img_colPi_fromBlocks (hv : v.mulVec.Surjective) (hv' : v'.mulVec.Surjective)
    (E : κ ⊕ κ' → P.Sub ι) :
    val (img (onRows ι (fromBlocks v 0 0 v')) (colPi E)) =
      val (img (onRows ι v) (colPi fun j => E (.inl j))) +
        val (img (onRows ι v') (colPi fun j => E (.inr j))) := by
  have onto := mulVec_surjective_fromBlocks_zero₂₁ (u := 0) hv hv'
  refine val_eq_val_add_val (Equiv.prodSumDistrib ι ρ ρ').symm fun z => ?_
  rw [mem_img_colPi onto, mem_img_colPi hv, mem_img_colPi hv']
  constructor
  · rintro ⟨x, hx, eq⟩
    refine ⟨⟨fun k => x (k.1, .inl k.2), fun j => hx (.inl j), fun i r => ?_⟩,
      fun k => x (k.1, .inr k.2), fun j => hx (.inr j), fun i r => ?_⟩
    · simpa using eq i (.inl r)
    · simpa using eq i (.inr r)
  · rintro ⟨⟨x, hx, eq⟩, x', hx', eq'⟩
    refine ⟨fun k => Sum.elim (fun j => x (k.1, j)) (fun j => x' (k.1, j)) k.2, ?_, ?_⟩
    · rintro (j | j)
      exacts [hx j, hx' j]
    · rintro i (r | r)
      · simpa using eq i r
      · simpa using eq' i r

theorem val_img_bordered_smul [DecidableEq ι] (a : O) (E : Unit ⊕ Unit → P.Sub ι) :
    val (img (onRows ι (a • 1 : Matrix Unit Unit O).bordered) (colPi E)) =
      val ((E (.inl ())).mapSup (a • 1) (E (.inr ()))) := by
  have eq : img (onRows ι (a • 1 : Matrix Unit Unit O).bordered) (colPi E) =
      cols Unit ((E (.inl ())).mapSup (a • 1) (E (.inr ()))) := by
    ext y
    rw [mem_img_colPi (bordered_mulVec_surjective _), mem_cols]
    simp only [Sub.mem_mapSup, onTuples_smul, onTuples_one]
    constructor
    · rintro ⟨x, hx, eq⟩ ⟨⟩
      exact ⟨_, hx _, _, hx _, funext fun i => by simpa using eq i ()⟩
    · intro h
      obtain ⟨x, hx, z, hz, eq⟩ := h ()
      refine ⟨fun k => Sum.elim (fun _ => x k.1) (fun _ => z k.1) k.2, ?_, fun i ⟨⟩ => ?_⟩
      · rintro (j | j)
        exacts [hx, hz]
      · simpa using congrFun eq i
  rw [eq, val_cols]
  simp

end Span

open Label in
theorem isLogVolume_img_colPi {P : PlaceModule O} (V : ProfileWithHeight → P.Sub ι)
    (mono : ∀ x, Monotone fun β : ℝ => V (x, β)) (c : ℝ) :
    IsLogVolume (R := O) (T := ProfileWithHeight) fun ρ _ _ _ v p =>
      val (img (onRows ι v) (colPi fun i => V (p i))) - card ρ * c where
  mul_mul_le l _ θ a a' hθ eq hv onto := by
    have le {p q : ProfileWithHeight} (h : p.1 = q.1 ∧ p.2 ≤ q.2) : V p ≤ V q := by
      obtain ⟨x, β⟩ := p
      obtain ⟨rfl, h⟩ : x = q.1 ∧ β ≤ q.2 := h
      exact mono _ h
    have := val_img_colPi_mul_mul_le l θ (E := fun i => V (a i)) (E' := fun i => V (a' i))
      (fun r j ne => le (hθ r j ne)) eq hv onto
    simp only [eq]
    linarith
  add_le u _ a a' hv hv' := by
    have := val_img_colPi_add_le u hv hv' fun j => V (Sum.elim a a' j)
    simp only [Sum.elim_inl, Sum.elim_inr, Fintype.card_sum, Nat.cast_add] at this ⊢
    linarith
  fromBlocks_eq a a' hv hv' := by
    have := val_img_colPi_fromBlocks hv hv' fun j => V (Sum.elim a a' j)
    simp only [Sum.elim_inl, Sum.elim_inr, Fintype.card_sum, Nat.cast_add] at this ⊢
    linarith

theorem val_img_bordered_one {P : PlaceModule O} (E : Unit ⊕ Unit → P.Sub ι) :
    val (img (onRows ι (1 : Matrix Unit Unit O).bordered) (colPi E)) =
      val (E (.inl ()) ⊔ E (.inr ())) := by
  classical
  simpa only [one_smul, Sub.mapSup_one] using val_img_bordered_smul 1 E

variable (s : Bool) (Z : hf.place.Sub ι)

open Label in
theorem isLogVolume_sideVol : IsLogVolume (sideVol hf s Z) :=
  isLogVolume_img_colPi (side hf s Z) (fun x _ _ le => op_mono s le_rfl <| Sub.box_mono fun _ =>
    (hf.action.hom (.copy 1)).isLax.monotone (hf.lattice_mono x le)) _

theorem sideVol_one [DecidableEq κ] (p : κ → ProfileWithHeight) :
    sideVol hf s Z (1 : Matrix κ κ O) p = ∑ i, (val (side hf s Z (p i)) - val (side hf s Z 0)) := by
  simp [sideVol, img_onRows_one, val_colPi]

theorem pairDegree_sideVol (p q : ProfileWithHeight) : pairDegree (sideVol hf s Z) p q =
    val (side hf s Z p ⊔ side hf s Z q) - val (side hf s Z 0) := by
  simp only [pairDegree, sideVol, val_img_bordered_one]
  simp

theorem hasOrderGE_sideVol {a e} (order : HasOrderGE f a e) : HasOrderGE (sideVol hf s Z) a e := by
  classical
  have balls : (a • 1 : Matrix ι ι O) ∈ (hf.place.ball 0 ι).hom (hf.place.ball e ι) := by
    rw [ball_eq_box (ι := ι), ball_eq_box (ι := ι)]
    intro x hx
    rw [onTuples_smul, onTuples_one]
    refine Sub.mem_box.2 fun i => ?_
    have := hf.smul_mem_hom order _ (Sub.mem_toSubmodule.1 (Sub.mem_box.1 hx i))
    rw [onTuples_smul, onTuples_one] at this
    exact this
  have keeps : (a • 1 : Matrix ι ι O) ∈ Z.hom Z :=
    Submodule.smul_mem _ a (Sub.one_mem_hom_iff_le.2 le_rfl)
  have zero : side hf s Z 0 = op s Z (hf.place.ball 0 ι) := by
    rw [← copy_lattice_zero_pow_eq_ball hf 1 0, neg_zero]
    rfl
  have deep : side hf s Z (0, -e) = op s Z (hf.place.ball e ι) := by
    rw [side, copy_lattice_zero_pow_eq_ball]
  have maps : (a • 1 : Matrix ι ι O) ∈ (side hf s Z 0).hom (side hf s Z (0, -e)) := by
    rw [zero, deep]
    cases s
    · exact fun x hx =>
        Sub.mem_inf.2 ⟨keeps x (Sub.mem_inf.1 hx).1, balls x (Sub.mem_inf.1 hx).2⟩
    · intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Sub.mem_sup.1 hx
      exact Sub.mem_sup.2 ⟨_, keeps y hy, _, balls z hz, (map_add ..).symm⟩
  have same : (side hf s Z 0).mapSup (a • 1) (side hf s Z (0, -e)) = side hf s Z (0, -e) :=
    (Sub.mapSup_le_iff.2 ⟨maps, le_rfl⟩).antisymm (Sub.right_le_mapSup ..)
  rw [HasOrderGE, sideVol_one, sideVol, val_img_bordered_smul]
  simp [same]

end ExactProducts
