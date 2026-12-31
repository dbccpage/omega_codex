import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Basic.DisjointProfiles
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Twists.BlockMatrices

open Gaussian Discrete Discrete.PartitionProfile Products Matrix ValuedModule
open scoped NNReal

noncomputable section

namespace ExactProducts

def labelJoin (p q : PartitionProfile × ℝ) : PartitionProfile × ℝ := (join p.1 q.1, p.2 + q.2)

def joinCoords : ((Site →₀ ℝ) × ℝ) × ((Site →₀ ℝ) × ℝ) →ₗ[ℝ] (Site →₀ ℝ) × ℝ where
  toFun a := (joinCoeffs (a.1.1, a.2.1), a.1.2 + a.2.2)
  map_add' := by
    intro a b
    refine Prod.ext ?_ ?_
    · exact map_add joinCoeffs (a.1.1, a.2.1) (b.1.1, b.2.1)
    · simp only [Prod.fst_add, Prod.snd_add]
      ring
  map_smul' := by
    intro c a
    refine Prod.ext ?_ ?_
    · exact map_smul joinCoeffs c (a.1.1, a.2.1)
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
      ring

theorem exists_labelJoin_frame (g g' : LocalPerm) :
    ∃ k : LocalPerm, ∀ a b, labelJoin (frame g a) (frame g' b) = frame k (joinCoords (a, b)) := by
  obtain ⟨k, hk⟩ := exists_smul_join g g'
  exact ⟨k, fun a b => Prod.ext ((hk ..).trans (congrArg (k • ·) (join_ofCoeffs ..))) rfl⟩

theorem smul_labelJoin (c : ℝ≥0) (p q : PartitionProfile × ℝ) :
    c • labelJoin p q = labelJoin (c • p) (c • q) :=
  Prod.ext (smul_join ..) (smul_add c p.2 q.2)

open Label in
theorem labelJoin_mono {p p' q q' : PartitionProfile × ℝ} (hp : p ≤ p') (hq : q ≤ q') :
    labelJoin p q ≤ labelJoin p' q' :=
  ⟨congrArg₂ join hp.1 hq.1, add_le_add hp.2 hq.2⟩

variable {O ρ κ : Type} [CommRing O] [Fintype ρ] [Fintype κ]
  {f : LabelledMatrixFun O (PartitionProfile × ℝ)}

open Label in
theorem apply_const (hf : IsConvexDegree f) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    (p : PartitionProfile × ℝ) : f v (fun _ => p) = Fintype.card ρ * p.2 := by
  classical
  have one : f (1 : Matrix ρ ρ O) (fun _ => p) = Fintype.card ρ * p.2 := by simp [hf.one]
  have onto : (1 : Matrix ρ ρ O).mulVec.Surjective := fun y => ⟨y, one_mulVec y⟩
  rw [← one]
  refine le_antisymm (hf.vol_le_of_ker_mul_le_ker v .const (by simpa) hv (by simp) rfl) ?_
  obtain ⟨u, hu⟩ := mulVec_surjective_iff_exists_right_inverse.1 hv
  refine hf.vol_le_of_ker_mul_le_ker u .const (by rwa [hu]) onto (fun x hx => ?_) rfl
  rwa [mulVec_mulVec, hu] at hx

theorem apply_zero (hf : IsConvexDegree f) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) :
    f v 0 = 0 :=
  (apply_const hf hv 0).trans (by simp)

open Label in
theorem apply_of_card_eq (hf : IsConvexDegree f) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    (card : Fintype.card ρ = Fintype.card κ) (p : κ → PartitionProfile × ℝ) :
    f v p = ∑ i, (p i).2 := by
  classical
  rw [← hf.one p]
  refine hf.eq_of_ker p hv (fun y => ⟨y, one_mulVec y⟩) (fun x => ?_) card
  rw [one_mulVec]
  exact ⟨fun hx => injective_of_surjective_of_card_eq hv card (hx.trans (mulVec_zero v).symm),
    fun hx => hx ▸ mulVec_zero v⟩

theorem apply_frames_add (hf : IsConvexDegree f) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    (g : κ → LocalPerm) (a e : κ → (Site →₀ ℝ) × ℝ) (c : ℝ)
    (common : ∀ t : ℝ, ∃ x, ∀ i, frame (g i) (t • e i) = (x, t * c)) :
    f v (frames g (a + e)) = f v (frames g a) + Fintype.card ρ * c := by
  refine (hf.convexOn hv g).apply_add_eq_of_le_on_line (M := 0) (fun t => ?_) a
  obtain ⟨x, hx⟩ := common t
  have eq : frames g (t • e) = fun _ => (x, t * c) := funext hx
  rw [eq, apply_const hf hv]
  exact le_of_eq (by ring)

theorem apply_frame_add (hf : IsConvexDegree f) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    (g : LocalPerm) (a : κ → (Site →₀ ℝ) × ℝ) (b : (Site →₀ ℝ) × ℝ) :
    f v (fun i => frame g (a i + b)) = f v (fun i => frame g (a i)) + Fintype.card ρ * b.2 :=
  apply_frames_add hf hv (fun _ => g) a (fun _ => b) b.2 fun t =>
    ⟨(frame g (t • b)).1, fun _ => rfl⟩

theorem apply_labelJoin_const (hf : IsConvexDegree f) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    (p : κ → PartitionProfile × ℝ) (q : PartitionProfile × ℝ) :
    f v (fun i => labelJoin (p i) q) = f v p + Fintype.card ρ * q.2 := by
  obtain ⟨g, a, rfl⟩ := exists_frames p
  obtain ⟨g', b, rfl⟩ := exists_frame q
  choose k hk using fun i => exists_labelJoin_frame (g i) g'
  have shift := apply_frames_add hf hv k (fun i => joinCoords (a i, 0))
    (fun _ => joinCoords (0, b)) b.2 fun t => ⟨join 0 (frame g' (t • b)).1, fun i => by
      rw [← map_smul, Prod.smul_mk, smul_zero, ← hk, frame_origin]
      exact Prod.ext rfl (zero_add _)⟩
  have left : (fun i => labelJoin (frames g a i) (frame g' b)) =
      frames k ((fun i => joinCoords (a i, 0)) + fun _ => joinCoords (0, b)) := funext fun i => by
    rw [frames, frames, hk, Pi.add_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have right : frames k (fun i => joinCoords (a i, 0)) =
      Prod.map (Symmetry.copy 0 • ·) id ∘ frames g a := funext fun i => by
    rw [frames, ← hk, frame_origin]
    exact Prod.ext (copy_zero_smul _).symm (add_zero _)
  rw [left, shift, right, hf.invariant _ hv]
  rfl

theorem apply_const_labelJoin (hf : IsConvexDegree f) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    (p : PartitionProfile × ℝ) (q : κ → PartitionProfile × ℝ) :
    f v (fun i => labelJoin p (q i)) = f v q + Fintype.card ρ * p.2 := by
  obtain ⟨g, a, rfl⟩ := exists_frames q
  obtain ⟨g', b, rfl⟩ := exists_frame p
  choose k hk using fun i => exists_labelJoin_frame g' (g i)
  have shift := apply_frames_add hf hv k (fun i => joinCoords (0, a i))
    (fun _ => joinCoords (b, 0)) b.2 fun t => ⟨join (frame g' (t • b)).1 0, fun i => by
      rw [← map_smul, Prod.smul_mk, smul_zero, ← hk, frame_origin]
      exact Prod.ext rfl (add_zero _)⟩
  have left : (fun i => labelJoin (frame g' b) (frames g a i)) =
      frames k ((fun i => joinCoords (0, a i)) + fun _ => joinCoords (b, 0)) := funext fun i => by
    rw [frames, frames, hk, Pi.add_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have right : frames k (fun i => joinCoords (0, a i)) =
      Prod.map (Symmetry.copy 1 • ·) id ∘ frames g a := funext fun i => by
    rw [frames, ← hk, frame_origin]
    exact Prod.ext (copy_one_smul _).symm (zero_add _)
  rw [left, shift, right, hf.invariant _ hv]
  rfl

theorem convexOn_smul (hf : IsConvexDegree f) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    (p : κ → PartitionProfile × ℝ) :
    ConvexOn ℝ (Set.Ici 0) fun t : ℝ => f v (t.toNNReal • p) := by
  obtain ⟨g, a, rfl⟩ := exists_frames p
  have line : ConvexOn ℝ (Set.Ici 0) fun t : ℝ => f v (frames g (t • a)) :=
    ((hf.convexOn hv g).comp_linearMap (LinearMap.toSpanSingleton ℝ _ a)).subset
      (Set.subset_univ _) (convex_Ici 0)
  refine line.congr fun t ht => ?_
  show f v (frames g (t • a)) = f v (t.toNNReal • frames g a)
  rw [← frames_smul, NNReal.smul_def, Real.coe_toNNReal t ht]

theorem mul_le_apply_smul (hf : IsConvexDegree f) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    {c : ℝ≥0} (hc : 1 ≤ c) (p : κ → PartitionProfile × ℝ) : c * f v p ≤ f v (c • p) := by
  have hc' : (1 : ℝ) ≤ c := hc
  have pos : (0 : ℝ) < c := by linarith
  have key := (convexOn_smul hf hv p).2 (x := 0) Set.self_mem_Ici (y := c) c.2
    (sub_nonneg.2 (inv_le_one_of_one_le₀ hc')) (inv_nonneg.2 pos.le) (sub_add_cancel ..)
  have zero : (0 : ℝ≥0) • p = 0 := by
    obtain ⟨g, a, rfl⟩ := exists_frames p
    rw [← frames_smul, zero_smul, frames_zero]
  simp only [smul_eq_mul, mul_zero, zero_add, inv_mul_cancel₀ pos.ne', Real.toNNReal_one, one_smul,
    Real.toNNReal_zero, zero, apply_zero hf hv, Real.toNNReal_coe] at key
  exact (le_inv_mul_iff₀ pos).1 key

theorem le_of_le_add_const (hf : IsConvexDegree f) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    {J : (κ → PartitionProfile × ℝ) → ℝ} (hom : ∀ c > (0 : ℝ≥0), ∀ p, J (c • p) = c * J p) {C : ℝ}
    (le : ∀ p, f v p ≤ J p + C) (p) : f v p ≤ J p := by
  by_contra lt
  have pos : 0 < f v p - J p := sub_pos.2 (not_le.1 lt)
  let c : ℝ≥0 := 1 + ⟨|C| / (f v p - J p), div_nonneg (abs_nonneg C) pos.le⟩
  have hc : 1 ≤ c := le_self_add
  have key := (mul_le_apply_smul hf hv hc p).trans (le (c • p))
  rw [hom c (one_pos.trans_le hc)] at key
  have val : (c : ℝ) = 1 + |C| / (f v p - J p) := rfl
  have cancel := div_mul_cancel₀ |C| pos.ne'
  rw [val] at key
  nlinarith [le_abs_self C]

theorem sub_le_sub_smul (hf : IsConvexDegree f) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    {J : (κ → PartitionProfile × ℝ) → ℝ} (hom : ∀ c > (0 : ℝ≥0), ∀ p, J (c • p) = c * J p)
    (le : ∀ p, f v p ≤ J p) {c : ℝ≥0} (hc : 1 ≤ c) (p) :
    J p - f v p ≤ J (c • p) - f v (c • p) := by
  have hc' : (1 : ℝ) ≤ c := hc
  have near (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
      f v (c • p) ≤ f v p + (c - 1) * J p + s * (J p - f v p) := by
    have pos : 0 < (c - 1 + s) / s := div_pos (by linarith [hs.1]) hs.1
    have key := (convexOn_smul hf hv p).2 (x := 1) (Set.mem_Ici.2 zero_le_one)
      (y := (c - 1 + s) / s) pos.le (sub_nonneg.2 hs.2.le) hs.1.le (sub_add_cancel ..)
    have cancel : s * ((c - 1 + s) / s) = c - 1 + s := mul_div_cancel₀ _ hs.1.ne'
    have point : (1 - s) • (1 : ℝ) + s • ((c - 1 + s) / s) = c := by
      rw [smul_eq_mul, smul_eq_mul, cancel]
      ring
    have far := mul_le_mul_of_nonneg_left (le (((c - 1 + s) / s).toNNReal • p)) hs.1.le
    rw [hom _ (Real.toNNReal_pos.2 pos), Real.coe_toNNReal _ pos.le, ← mul_assoc, cancel] at far
    rw [point] at key
    simp only [smul_eq_mul, Real.toNNReal_one, one_smul, Real.toNNReal_coe] at key
    linarith
  have limit : f v (c • p) ≤ f v p + (c - 1) * J p + 0 * (J p - f v p) :=
    ContinuousWithinAt.closure_le (x := 0) (f := fun _ => f v (c • p))
      (g := fun s : ℝ => f v p + (c - 1) * J p + s * (J p - f v p)) (by simp) (by fun_prop)
      (by fun_prop) near
  rw [hom c (one_pos.trans_le hc)]
  linarith

end ExactProducts
