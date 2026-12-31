import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter Topology Function
namespace ArtinAllFieldsProofs.BigCellConstantTerm
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Op
open ArtinSoluble.L ArtinSoluble.L.Loc

variable {p : ℕ} [Fact p.Prime] {K : PField p} {a b : ℕ}

def radSub (K : PField p) (a b : ℕ) : AddSubgroup (Matrix (Fin a) (Fin b) K) where
  carrier := radInt K a b
  zero_mem' := by
    intro r c
    simp
  add_mem' := by
    intro x y hx hy r c
    simp only [Matrix.add_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx r c) (hy r c))
  neg_mem' := by
    intro x hx r c
    simpa using hx r c

theorem mem_radSub {x : Matrix (Fin a) (Fin b) K} : x ∈ radSub K a b ↔ x ∈ radInt K a b := Iff.rfl

theorem closure_radInt : AddSubgroup.closure (radInt K a b) = radSub K a b :=
  le_antisymm (AddSubgroup.closure_le _ |>.2 fun _ h => h) fun _ h => AddSubgroup.subset_closure h

theorem out_mem_radInt_iff (q : Matrix (Fin a) (Fin b) K ⧸ AddSubgroup.closure (radInt K a b)) :
    Quotient.out q ∈ radInt K a b ↔ q = 0 := by
  have key : ∀ m, m ∈ radInt K a b ↔ m ∈ AddSubgroup.closure (radInt K a b) := by
    intro m
    rw [closure_radInt]
    rfl
  rw [key, ← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.out_eq']

def bA (g : GL (Fin (a + b)) K) : SquareMatrix₁₃ a K := ((blk (a := a) (b := b)).symm (g : SquareMatrix₁₃ (a + b) K)).toBlocks₁₁
def bB (g : GL (Fin (a + b)) K) : Matrix (Fin a) (Fin b) K := ((blk (a := a) (b := b)).symm (g : SquareMatrix₁₃ (a + b) K)).toBlocks₁₂
def bC (g : GL (Fin (a + b)) K) : Matrix (Fin b) (Fin a) K := ((blk (a := a) (b := b)).symm (g : SquareMatrix₁₃ (a + b) K)).toBlocks₂₁
def bD (g : GL (Fin (a + b)) K) : SquareMatrix₁₃ b K := ((blk (a := a) (b := b)).symm (g : SquareMatrix₁₃ (a + b) K)).toBlocks₂₂

theorem blk_symm_eq (g : GL (Fin (a + b)) K) :
    (blk (a := a) (b := b)).symm (g : SquareMatrix₁₃ (a + b) K) = fromBlocks (bA g) (bB g) (bC g) (bD g) :=
  (fromBlocks_toBlocks _).symm

def toU {n : ℕ} (X : SquareMatrix₁₃ n K) : GL (Fin n) K := if h : IsUnit X.det then nonsingInvUnit X h else 1

theorem toGeneralLinear_val {n : ℕ} (X : SquareMatrix₁₃ n K) (h : IsUnit X.det) : ((toU X : GL (Fin n) K) : SquareMatrix₁₃ n K) = X := by
  rw [toU, dif_pos h]
  rfl

theorem toGeneralLinear_inv_val {n : ℕ} (X : SquareMatrix₁₃ n K) (h : IsUnit X.det) : (((toU X)⁻¹ : GL (Fin n) K) : SquareMatrix₁₃ n K) = X⁻¹ := by
  rw [toU, dif_pos h]
  rfl

theorem toGeneralLinear_coe {n : ℕ} (u : GL (Fin n) K) : toU (u : SquareMatrix₁₃ n K) = u := by
  ext : 1
  exact toGeneralLinear_val _ (isUnits_det_units u)

def fL {B : Type} [AddCommGroup B] (f : GL (Fin a) K × GL (Fin b) K → B) (X : SquareMatrix₁₃ a K) (Y : SquareMatrix₁₃ b K) : B :=
  if IsUnit X.det ∧ IsUnit Y.det then f (toU X, toU Y) else 0

def bigFn {B : Type} [AddCommGroup B] (f : GL (Fin a) K × GL (Fin b) K → B) (g : GL (Fin (a + b)) K) : B :=
  if IsUnit (bD g).det ∧ bB g * (bD g)⁻¹ ∈ radInt K a b ∧ (bD g)⁻¹ * bC g ∈ radInt K b a then
    fL f (bA g - bB g * (bD g)⁻¹ * bC g) (bD g) else 0

theorem blk_symm_rad_mul (m : Matrix (Fin a) (Fin b) K) (g : GL (Fin (a + b)) K) :
    (blk (a := a) (b := b)).symm ((rad m * g : GL (Fin (a + b)) K) : SquareMatrix₁₃ (a + b) K) =
      fromBlocks (bA g + m * bC g) (bB g + m * bD g) (bC g) (bD g) := by
  have h1 : ((rad m * g : GL (Fin (a + b)) K) : SquareMatrix₁₃ (a + b) K) = blk (fromBlocks 1 m 0 1) * (g : SquareMatrix₁₃ (a + b) K) := rfl
  rw [h1, map_mul, AlgEquiv.symm_apply_apply, blk_symm_eq, fromBlocks_multiply]
  simp

theorem radInv_bigFn {B : Type} [AddCommGroup B] (f : GL (Fin a) K × GL (Fin b) K → B) :
    RadInv (a := a) (b := b) (bigFn f) := by
  intro m hm g
  have e := blk_symm_rad_mul m g
  have hA : bA (rad m * g) = bA g + m * bC g := by rw [bA, e, toBlocks_fromBlocks₁₁]
  have hB : bB (rad m * g) = bB g + m * bD g := by rw [bB, e, toBlocks_fromBlocks₁₂]
  have hC : bC (rad m * g) = bC g := by rw [bC, e, toBlocks_fromBlocks₂₁]
  have hD : bD (rad m * g) = bD g := by rw [bD, e, toBlocks_fromBlocks₂₂]
  unfold bigFn
  rw [hA, hB, hC, hD]
  by_cases hu : IsUnit (bD g).det
  · have hx : (bB g + m * bD g) * (bD g)⁻¹ = bB g * (bD g)⁻¹ + m := by
      rw [Matrix.add_mul, mul_nonsing_inv_cancel_right _ _ hu]
    have hmem : bB g * (bD g)⁻¹ + m ∈ radInt K a b ↔ bB g * (bD g)⁻¹ ∈ radInt K a b := by
      constructor
      · intro h
        have h2 := (radSub K a b).sub_mem (mem_radSub.2 h) (mem_radSub.2 hm)
        rw [add_sub_cancel_right] at h2
        exact mem_radSub.1 h2
      · intro h
        exact mem_radSub.1 ((radSub K a b).add_mem (mem_radSub.2 h) (mem_radSub.2 hm))
    have hl : bA g + m * bC g - (bB g + m * bD g) * (bD g)⁻¹ * bC g = bA g - bB g * (bD g)⁻¹ * bC g := by
      rw [hx, Matrix.add_mul]
      abel
    rw [hl, hx, hmem]
  · rw [if_neg (fun h => hu h.1), if_neg (fun h => hu h.1)]

theorem bigFn_rad_levi {B : Type} [AddCommGroup B] (f : GL (Fin a) K × GL (Fin b) K → B)
    (y : Matrix (Fin a) (Fin b) K) (l : GL (Fin a) K × GL (Fin b) K) :
    bigFn f (rad y * levi l) = if y ∈ radInt K a b then f l else 0 := by
  have e : (blk (a := a) (b := b)).symm ((rad y * levi l : GL (Fin (a + b)) K) : SquareMatrix₁₃ (a + b) K) =
      fromBlocks (l.1 : SquareMatrix₁₃ a K) (y * (l.2 : SquareMatrix₁₃ b K)) 0 (l.2 : SquareMatrix₁₃ b K) := by
    have h1 : ((rad y * levi l : GL (Fin (a + b)) K) : SquareMatrix₁₃ (a + b) K) =
        blk (fromBlocks 1 y 0 1) * blk (fromBlocks (l.1 : SquareMatrix₁₃ a K) 0 0 (l.2 : SquareMatrix₁₃ b K)) := rfl
    rw [h1, ← map_mul, AlgEquiv.symm_apply_apply, fromBlocks_multiply]
    simp
  have hA : bA (rad y * levi l) = l.1 := by rw [bA, e, toBlocks_fromBlocks₁₁]
  have hB : bB (rad y * levi l) = y * (l.2 : SquareMatrix₁₃ b K) := by rw [bB, e, toBlocks_fromBlocks₁₂]
  have hC : bC (rad y * levi l) = 0 := by rw [bC, e, toBlocks_fromBlocks₂₁]
  have hD : bD (rad y * levi l) = l.2 := by rw [bD, e, toBlocks_fromBlocks₂₂]
  have hu2 := isUnits_det_units l.2
  have hu1 := isUnits_det_units l.1
  unfold bigFn
  rw [hA, hB, hC, hD, mul_nonsing_inv_cancel_right _ _ hu2]
  have h0 : ((l.2 : SquareMatrix₁₃ b K))⁻¹ * (0 : Matrix (Fin b) (Fin a) K) ∈ radInt K b a := by
    rw [Matrix.mul_zero]
    exact (radSub K b a).zero_mem
  have h0' : (0 : Matrix (Fin b) (Fin a) K) ∈ radInt K b a := (radSub K b a).zero_mem
  simp only [hu2, true_and, Matrix.mul_zero, sub_zero]
  unfold fL
  simp only [hu1, hu2, h0', and_self, and_true, if_true, toGeneralLinear_coe, Prod.mk.eta]

theorem cosetSum_bigFn {B : Type} [AddCommGroup B] (f : GL (Fin a) K × GL (Fin b) K → B)
    (l : GL (Fin a) K × GL (Fin b) K) :
    cosetSum (radInt K a b) (fun m => bigFn f (rad m * levi l)) = f l := by
  unfold cosetSum
  simp only [bigFn_rad_levi, out_mem_radInt_iff]
  rw [finsum_eq_single _ 0 (fun q hq => by simp [hq])]
  simp


def lowerRadical (n : Matrix (Fin b) (Fin a) K) : GL (Fin (a + b)) K :=
  ⟨blk (fromBlocks 1 0 n 1), blk (fromBlocks 1 0 (-n) 1), by rw [← map_mul, fromBlocks_multiply]; simp,
    by rw [← map_mul, fromBlocks_multiply]; simp⟩

theorem blk_symm_phi (x : Matrix (Fin a) (Fin b) K) (l : GL (Fin a) K × GL (Fin b) K) (n : Matrix (Fin b) (Fin a) K) :
    (blk (a := a) (b := b)).symm ((rad x * levi l * lowerRadical n : GL (Fin (a + b)) K) : SquareMatrix₁₃ (a + b) K) =
      fromBlocks ((l.1 : SquareMatrix₁₃ a K) + x * (l.2 : SquareMatrix₁₃ b K) * n) (x * (l.2 : SquareMatrix₁₃ b K)) ((l.2 : SquareMatrix₁₃ b K) * n) (l.2 : SquareMatrix₁₃ b K) := by
  have h1 : ((rad x * levi l * lowerRadical n : GL (Fin (a + b)) K) : SquareMatrix₁₃ (a + b) K) =
      blk (fromBlocks 1 x 0 1) * blk (fromBlocks (l.1 : SquareMatrix₁₃ a K) 0 0 (l.2 : SquareMatrix₁₃ b K)) * blk (fromBlocks 1 0 n 1) := rfl
  rw [h1, ← map_mul, ← map_mul, AlgEquiv.symm_apply_apply, fromBlocks_multiply, fromBlocks_multiply]
  simp [Matrix.mul_assoc]

theorem det_schur (g : GL (Fin (a + b)) K) (hu : IsUnit (bD g).det) :
    IsUnit (bA g - bB g * (bD g)⁻¹ * bC g).det := by
  let _ := (bD g).invertibleOfIsUnitDet hu
  have h1 := det_fromBlocks₂₂ (bA g) (bB g) (bC g) (bD g)
  rw [← blk_symm_eq, Matrix.invOf_eq_nonsing_inv] at h1
  have h2 : IsUnit ((blk (a := a) (b := b)).symm (g : SquareMatrix₁₃ (a + b) K)).det := by
    rw [show (blk (a := a) (b := b)).symm (g : SquareMatrix₁₃ (a + b) K) = (g : SquareMatrix₁₃ (a + b) K).submatrix finSumFinEquiv finSumFinEquiv
      from rfl, det_submatrix_equiv_self]
    exact isUnits_det_units g
  rw [h1] at h2
  exact isUnit_of_mul_isUnit_right h2

theorem support_bigFn {B : Type} [AddCommGroup B] (f : GL (Fin a) K × GL (Fin b) K → B) (g : GL (Fin (a + b)) K)
    (h : bigFn f g ≠ 0) : g ∈ (fun t : Matrix (Fin a) (Fin b) K × (GL (Fin a) K × GL (Fin b) K) × Matrix (Fin b) (Fin a) K =>
      rad t.1 * levi t.2.1 * lowerRadical t.2.2) '' (radInt K a b ×ˢ tsupport f ×ˢ radInt K b a) := by
  unfold bigFn at h
  split_ifs at h with hc
  · obtain ⟨hu, hx, hn⟩ := hc
    unfold fL at h
    split_ifs at h with hc2
    · refine ⟨(bB g * (bD g)⁻¹, (toU (bA g - bB g * (bD g)⁻¹ * bC g), toU (bD g)), (bD g)⁻¹ * bC g),
        ⟨hx, subset_tsupport f h, hn⟩, ?_⟩
      ext : 1
      apply (blk (a := a) (b := b)).symm.injective
      simp only
      rw [blk_symm_phi, toGeneralLinear_val _ hc2.1, toGeneralLinear_val _ hu, blk_symm_eq, nonsing_inv_mul_cancel_right _ _ hu,
        mul_nonsing_inv_cancel_left _ _ hu, Matrix.mul_assoc (bB g), sub_add_cancel]
    · exact absurd rfl h
  · exact absurd rfl h

theorem isClopen_radInt (a b : ℕ) : IsClopen (radInt K a b) := by
  have e : radInt K a b = ⋂ r : Fin a, ⋂ c : Fin b,
      (fun m : Matrix (Fin a) (Fin b) K => m r c) ⁻¹' Metric.closedBall (0 : K) 1 := by
    ext m
    simp [radInt]
  rw [e]
  exact isClopen_iInter_of_finite fun r => isClopen_iInter_of_finite fun c =>
    (IsUltrametricDist.isClopen_closedBall (0 : K) one_ne_zero).preimage (continuous_id.matrix_elem r c)

theorem isCompact_radInt [FiniteDimensional ℚ_[p] K] (a b : ℕ) : IsCompact (radInt K a b) := by
  let _ : NormedSpace ℚ_[p] K := ⟨fun c x => norm_smul_le c (x : PadicAlgCl p)⟩
  have _ := FiniteDimensional.proper ℚ_[p] K
  have e : radInt K a b = Set.pi Set.univ fun _ : Fin a => Set.pi Set.univ fun _ : Fin b => Metric.closedBall (0 : K) 1 := by
    ext m
    constructor
    · intro hm r _ c _
      exact mem_closedBall_zero_iff.2 (hm r c)
    · intro hm r c
      exact mem_closedBall_zero_iff.1 (hm r trivial c trivial)
  rw [e]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _

theorem continuous_blk : Continuous (blk (a := a) (b := b) : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) K → SquareMatrix₁₃ (a + b) K) :=
  continuous_id.matrix_reindex _ _

theorem continuous_blk_symm :
    Continuous fun g : GL (Fin (a + b)) K => (blk (a := a) (b := b)).symm (g : SquareMatrix₁₃ (a + b) K) :=
  Units.continuous_val.matrix_submatrix _ _

theorem continuous_blockA : Continuous (bA (K := K) (a := a) (b := b)) :=
  continuous_matrix fun i j => continuous_blk_symm.matrix_elem (Sum.inl i) (Sum.inl j)
theorem continuous_blockB : Continuous (bB (K := K) (a := a) (b := b)) :=
  continuous_matrix fun i j => continuous_blk_symm.matrix_elem (Sum.inl i) (Sum.inr j)
theorem continuous_blockC : Continuous (bC (K := K) (a := a) (b := b)) :=
  continuous_matrix fun i j => continuous_blk_symm.matrix_elem (Sum.inr i) (Sum.inl j)
theorem continuous_blockD : Continuous (bD (K := K) (a := a) (b := b)) :=
  continuous_matrix fun i j => continuous_blk_symm.matrix_elem (Sum.inr i) (Sum.inr j)

theorem continuous_rad : Continuous (rad : Matrix (Fin a) (Fin b) K → GL (Fin (a + b)) K) :=
  Units.continuous_iff.2 ⟨continuous_blk.comp (continuous_const.matrix_fromBlocks continuous_id continuous_const continuous_const),
    continuous_blk.comp (continuous_const.matrix_fromBlocks continuous_neg continuous_const continuous_const)⟩

theorem continuous_lowerRadical : Continuous (lowerRadical : Matrix (Fin b) (Fin a) K → GL (Fin (a + b)) K) :=
  Units.continuous_iff.2 ⟨continuous_blk.comp (continuous_const.matrix_fromBlocks continuous_const continuous_id continuous_const),
    continuous_blk.comp (continuous_const.matrix_fromBlocks continuous_const continuous_neg continuous_const)⟩

theorem continuous_levi : Continuous (levi : GL (Fin a) K × GL (Fin b) K → GL (Fin (a + b)) K) := by
  have hv : Continuous fun l : GL (Fin a) K × GL (Fin b) K => ((levi l : GL (Fin (a + b)) K) : SquareMatrix₁₃ (a + b) K) :=
    continuous_blk.comp ((Units.continuous_val.comp continuous_fst).matrix_fromBlocks continuous_const continuous_const
      (Units.continuous_val.comp continuous_snd))
  refine Units.continuous_iff.2 ⟨hv, ?_⟩
  simp only [← map_inv]
  exact hv.comp continuous_inv

theorem continuous_phi : Continuous fun t : Matrix (Fin a) (Fin b) K × (GL (Fin a) K × GL (Fin b) K) × Matrix (Fin b) (Fin a) K =>
    rad t.1 * levi t.2.1 * lowerRadical t.2.2 :=
  ((continuous_rad.comp continuous_fst).mul (continuous_levi.comp continuous_snd.fst)).mul
    (continuous_lowerRadical.comp continuous_snd.snd)

theorem continuousAt_mat_mul {X : Type} [TopologicalSpace X] {l m n : Type} [Fintype m] {A : X → Matrix l m K}
    {B' : X → Matrix m n K} {x : X} (hA : ContinuousAt A x) (hB : ContinuousAt B' x) :
    ContinuousAt (fun y => A y * B' y) x :=
  ContinuousAt.comp (g := fun q : Matrix l m K × Matrix m n K => q.1 * q.2)
    (continuous_fst.matrix_mul continuous_snd).continuousAt (hA.prodMk hB)

theorem continuousAt_mat_inv {X : Type} [TopologicalSpace X] {n : ℕ} {M : X → SquareMatrix₁₃ n K} {x₀ : X}
    (hM : ContinuousAt M x₀) (hu : IsUnit (M x₀).det) : ContinuousAt (fun x => (M x)⁻¹) x₀ :=
  ContinuousAt.comp (g := fun A : SquareMatrix₁₃ n K => A⁻¹) (continuousAt_matrix_inv _ (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (isUnit_iff_ne_zero.1 hu))) hM

theorem eventually_isUnit_det {X : Type} [TopologicalSpace X] {n : ℕ} {M : X → SquareMatrix₁₃ n K} {x₀ : X}
    (hM : ContinuousAt M x₀) (hu : IsUnit (M x₀).det) : ∀ᶠ x in 𝓝 x₀, IsUnit (M x).det :=
  ((ContinuousAt.comp (g := fun A : SquareMatrix₁₃ n K => A.det) (continuous_id.matrix_det).continuousAt hM).eventually_ne
    (isUnit_iff_ne_zero.1 hu)).mono fun _ hx => isUnit_iff_ne_zero.2 hx

theorem continuousAt_toGeneralLinear {X : Type} [TopologicalSpace X] {n : ℕ} {M : X → SquareMatrix₁₃ n K} {x₀ : X}
    (hM : ContinuousAt M x₀) (hu : IsUnit (M x₀).det) : ContinuousAt (fun x => toU (M x)) x₀ := by
  rw [Units.isInducing_embedProduct.continuousAt_iff]
  refine ContinuousAt.congr (hM.prodMk (MulOpposite.continuous_op.continuousAt.comp (continuousAt_mat_inv hM hu))) ?_
  filter_upwards [eventually_isUnit_det hM hu] with x hx
  show _ = Units.embedProduct _ (toU (M x))
  rw [Units.embedProduct_apply, toGeneralLinear_val _ hx, toGeneralLinear_inv_val _ hx]
  rfl

theorem eventually_mem_iff {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S : Set Y} (hS : IsClopen S)
    {φ : X → Y} {x₀ : X} (h : ContinuousAt φ x₀) : ∀ᶠ x in 𝓝 x₀, (φ x ∈ S ↔ φ x₀ ∈ S) := by
  by_cases hx : φ x₀ ∈ S
  · filter_upwards [h.preimage_mem_nhds (hS.isOpen.mem_nhds hx)] with x hx'
    exact iff_of_true hx' hx
  · filter_upwards [h.preimage_mem_nhds (hS.compl.isOpen.mem_nhds hx)] with x hx'
    exact iff_of_false hx' hx

theorem isCc_bigFn [FiniteDimensional ℚ_[p] K] {B : Type} [AddCommGroup B] (f : GL (Fin a) K × GL (Fin b) K → B) (h : IsCc f) : IsCc (bigFn f) := by
  set C := (fun t : Matrix (Fin a) (Fin b) K × (GL (Fin a) K × GL (Fin b) K) × Matrix (Fin b) (Fin a) K =>
      rad t.1 * levi t.2.1 * lowerRadical t.2.2) '' (radInt K a b ×ˢ tsupport f ×ˢ radInt K b a) with hCdef
  have hCc : IsCompact C :=
    ((isCompact_radInt a b).prod (h.compact.prod (isCompact_radInt b a))).image continuous_phi
  have hCU : ∀ g ∈ C, IsUnit (bD g).det := by
    rintro g ⟨t, -, rfl⟩
    have e := blk_symm_phi t.1 t.2.1 t.2.2
    rw [bD, e, toBlocks_fromBlocks₂₂]
    exact isUnits_det_units _
  refine ⟨?_, HasCompactSupport.intro hCc fun g hg => by_contra fun h' => hg (support_bigFn f g h')⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g₀
  by_cases hu : IsUnit (bD g₀).det
  · have hD : ContinuousAt bD g₀ := continuous_blockD.continuousAt
    have hinv : ContinuousAt (fun g => (bD g)⁻¹) g₀ := continuousAt_mat_inv hD hu
    have hx : ContinuousAt (fun g => bB g * (bD g)⁻¹) g₀ := continuousAt_mat_mul continuous_blockB.continuousAt hinv
    have hn : ContinuousAt (fun g => (bD g)⁻¹ * bC g) g₀ := continuousAt_mat_mul hinv continuous_blockC.continuousAt
    have hl : ContinuousAt (fun g => bA g - bB g * (bD g)⁻¹ * bC g) g₀ :=
      continuous_blockA.continuousAt.sub (continuousAt_mat_mul hx continuous_blockC.continuousAt)
    have hψ : ContinuousAt (fun g => (toU (bA g - bB g * (bD g)⁻¹ * bC g), toU (bD g))) g₀ :=
      (continuousAt_toGeneralLinear hl (det_schur g₀ hu)).prodMk (continuousAt_toGeneralLinear hD hu)
    have e4 := hψ.preimage_mem_nhds ((h.smooth.isOpen_fiber
      (f (toU (bA g₀ - bB g₀ * (bD g₀)⁻¹ * bC g₀), toU (bD g₀)))).mem_nhds rfl)
    filter_upwards [eventually_isUnit_det hD hu, eventually_mem_iff (isClopen_radInt a b) hx,
      eventually_mem_iff (isClopen_radInt b a) hn, e4] with g h1 h2 h3 h4
    unfold bigFn
    rw [h2, h3]
    simp only [h1, hu, true_and]
    split_ifs
    · unfold fL
      rw [if_pos ⟨det_schur g h1, h1⟩, if_pos ⟨det_schur g₀ hu, hu⟩]
      exact h4
    · rfl
  · have h0 : bigFn f g₀ = 0 := by
      unfold bigFn
      rw [if_neg (fun h => hu h.1)]
    have hC : g₀ ∉ C := fun hg => hu (hCU g₀ hg)
    filter_upwards [hCc.isClosed.isOpen_compl.mem_nhds hC] with g hg
    rw [h0]
    by_contra h'
    exact hg (support_bigFn f g h')

end ArtinAllFieldsProofs.BigCellConstantTerm
