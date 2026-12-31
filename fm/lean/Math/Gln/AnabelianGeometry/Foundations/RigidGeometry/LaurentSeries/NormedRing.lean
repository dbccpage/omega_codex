import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.Convolution
noncomputable section
open Filter Topology BoundedContinuousFunction PadicSections.G.LtL_L0_A
namespace PadicSections.G.LtL_L0_B

def Bd (S : Type) [NormedCommRing S] : AddSubgroup (ℤ →ᵇ S) where
  carrier := {f | Tendsto (fun i => f i) atBot (𝓝 0)}
  zero_mem' := by
    show Tendsto (fun i => (0 : ℤ →ᵇ S) i) atBot (𝓝 0)
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℤ => (0 : S)) atBot (𝓝 0))
  add_mem' := by
    intro a b ha hb
    show Tendsto (fun i => (a + b) i) atBot (𝓝 0)
    simpa using (show Tendsto (fun i => a i) atBot (𝓝 0) from ha).add
      (show Tendsto (fun i => b i) atBot (𝓝 0) from hb)
  neg_mem' := by
    intro a ha
    show Tendsto (fun i => (-a) i) atBot (𝓝 0)
    simpa using (show Tendsto (fun i => a i) atBot (𝓝 0) from ha).neg

abbrev R1 (S : Type) [NormedCommRing S] := ↥(Bd S)

variable {S : Type} [NormedCommRing S]

theorem norm_apply_le_norm_R1 (x : R1 S) (i : ℤ) : ‖x.1 i‖ ≤ ‖x.1‖ := x.1.norm_coe_le_norm i

theorem boundedLaurent_tendsto_atBot (x : R1 S) : Tendsto (fun i => x.1 i) atBot (𝓝 0) := x.2

theorem boundedLaurent_ext {x y : R1 S} (h : ∀ i, x.1 i = y.1 i) : x = y :=
  Subtype.ext (BoundedContinuousFunction.ext h)

variable [IsUltrametricDist S]

def BoundedLaurentMul (x y : R1 S) : R1 S :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (cv x.1 y.1) (‖x.1‖ * ‖y.1‖)
    (norm_convolution_le_mul (norm_nonneg _) (norm_nonneg _) (norm_apply_le_norm_R1 x) (norm_apply_le_norm_R1 y)),
   tendsto_convolution_atBot (norm_nonneg _) (norm_nonneg _) (norm_apply_le_norm_R1 x) (norm_apply_le_norm_R1 y) (boundedLaurent_tendsto_atBot x) (boundedLaurent_tendsto_atBot y)⟩

omit [IsUltrametricDist S] in
theorem norm_e1_le_norm_one (i : ℤ) : ‖e1 S i‖ ≤ ‖(1 : S)‖ := by
  unfold e1; split_ifs <;> simp

omit [IsUltrametricDist S] in
theorem tendsto_unitSeq_atBot : Tendsto (e1 S) atBot (𝓝 0) :=
  tendsto_const_nhds.congr' (eventually_atBot.2 ⟨-1, fun i hi => by simp [e1, show i ≠ 0 by omega]⟩)

def BoundedLaurentOne (S : Type) [NormedCommRing S] : R1 S :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (e1 S) ‖(1 : S)‖ norm_e1_le_norm_one, tendsto_unitSeq_atBot⟩

instance L0B_instMul : Mul (R1 S) := ⟨BoundedLaurentMul⟩
instance L0B_instOne : One (R1 S) := ⟨BoundedLaurentOne S⟩

theorem boundedLaurent_mul_coeff (x y : R1 S) (n : ℤ) : (x * y).1 n = cv x.1 y.1 n := rfl
omit [IsUltrametricDist S] in
theorem boundedLaurent_one_coeff (n : ℤ) : (1 : R1 S).1 n = e1 S n := rfl

variable [CompleteSpace S]

theorem boundedLaurent_mul_assoc (x y z : R1 S) : x * y * z = x * (y * z) := boundedLaurent_ext fun n => by
  show cv (cv x.1 y.1) z.1 n = cv x.1 (cv y.1 z.1) n
  have hM : 0 ≤ max ‖x.1‖ (max ‖y.1‖ ‖z.1‖) := le_max_of_le_left (norm_nonneg _)
  exact laurentConvolution_assoc hM (fun i => (norm_apply_le_norm_R1 x i).trans (le_max_left _ _))
    (fun i => (norm_apply_le_norm_R1 y i).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (fun i => (norm_apply_le_norm_R1 z i).trans ((le_max_right _ _).trans (le_max_right _ _)))
    (boundedLaurent_tendsto_atBot x) (boundedLaurent_tendsto_atBot y) (boundedLaurent_tendsto_atBot z) n

omit [CompleteSpace S] in
theorem boundedLaurent_mul_comm (x y : R1 S) : x * y = y * x := boundedLaurent_ext fun n => laurentConvolution_comm x.1 y.1 n

theorem boundedLaurent_left_distrib (x y z : R1 S) : x * (y + z) = x * y + x * z := boundedLaurent_ext fun n => by
  show cv x.1 (fun i => y.1 i + z.1 i) n = cv x.1 y.1 n + cv x.1 z.1 n
  exact laurentConvolution_add (norm_apply_le_norm_R1 x) (fun i => (norm_apply_le_norm_R1 y i).trans (le_max_left _ _))
    (fun i => (norm_apply_le_norm_R1 z i).trans (le_max_right _ _)) (boundedLaurent_tendsto_atBot x) (boundedLaurent_tendsto_atBot y) (boundedLaurent_tendsto_atBot z) n

theorem boundedLaurent_right_distrib (x y z : R1 S) : (x + y) * z = x * z + y * z := by
  rw [boundedLaurent_mul_comm, boundedLaurent_left_distrib, boundedLaurent_mul_comm z, boundedLaurent_mul_comm z]

omit [CompleteSpace S] in
theorem boundedLaurent_zero_mul (x : R1 S) : 0 * x = 0 := boundedLaurent_ext fun n => by
  show cv (fun _ => (0 : S)) x.1 n = 0
  simp [cv]

omit [CompleteSpace S] in
theorem boundedLaurent_mul_zero (x : R1 S) : x * 0 = 0 := by rw [boundedLaurent_mul_comm, boundedLaurent_zero_mul]

omit [CompleteSpace S] in
theorem boundedLaurent_one_mul (x : R1 S) : 1 * x = x := boundedLaurent_ext fun n => one_laurentConvolution x.1 n

omit [CompleteSpace S] in
theorem boundedLaurent_mul_one (x : R1 S) : x * 1 = x := by rw [boundedLaurent_mul_comm, boundedLaurent_one_mul]

instance L0B_instCommRing : CommRing (R1 S) :=
  { (inferInstance : AddCommGroup (R1 S)) with
    mul := (· * ·)
    one := 1
    mul_assoc := boundedLaurent_mul_assoc
    one_mul := boundedLaurent_one_mul
    mul_one := boundedLaurent_mul_one
    zero_mul := boundedLaurent_zero_mul
    mul_zero := boundedLaurent_mul_zero
    left_distrib := boundedLaurent_left_distrib
    right_distrib := boundedLaurent_right_distrib
    mul_comm := boundedLaurent_mul_comm }

omit [CompleteSpace S] in
theorem boundedLaurent_norm_mul_le (x y : R1 S) : ‖x * y‖ ≤ ‖x‖ * ‖y‖ := by
  show ‖(x * y).1‖ ≤ ‖x.1‖ * ‖y.1‖
  rw [BoundedContinuousFunction.norm_le (by positivity)]
  intro n
  exact norm_convolution_le_mul (norm_nonneg _) (norm_nonneg _) (norm_apply_le_norm_R1 x) (norm_apply_le_norm_R1 y) n

instance L0B_instNormedCommRing : NormedCommRing (R1 S) :=
  { (inferInstance : NormedAddCommGroup (R1 S)), L0B_instCommRing with
    norm_mul_le := boundedLaurent_norm_mul_le }

end PadicSections.G.LtL_L0_B
