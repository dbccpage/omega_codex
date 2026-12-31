import Gln.GaussianModel.AbcAndZeta.ModuloPrime.DigitProfile.Basic
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.Steps
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Saturation.LeastSaturatingFamily
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Arc.ResidueReduction
later_mathlib

open Function Topology Discrete CatZeroCone EuclideanCone MetricLattice CompleteMetricLattice
open Filter hiding map_inf map_sup map_bot map_top
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP

namespace Indicator

variable {X : Type*} [CatZeroCone X] [MulAction LocalPerm X] [EntropyCone X] {p : ℕ} [Fact p.Prime]
  {n k : ℕ} {e : Indicator X (ZMod (p ^ n))}

local notation "P" k:max => nsmulAddMonoidHom (p ^ k)

variable (X p n k) in
abbrev torsion : Indicator X (ZMod (p ^ n)) := .preimage ⊥ (P k)

theorem le_torsion_iff : e ≤ torsion X p n k ↔ e.restrict (P k) = ⊥ :=
  (gc_restrict_preimage X _ e ⊥).symm.trans le_bot_iff

theorem restrict_pow_eq_bot (le : n ≤ k) : e.restrict (P k) = ⊥ :=
  restrict_nsmul_eq_bot (pow_nsmul_eq_zero le)

open CenteredFamily in
theorem torsion_eq_restrict (le : k ≤ n) : torsion X p n k = restrict ⊤ (reductionHom le) := by
  refine le_antisymm ?_ (le_torsion_iff.2 ?_)
  ·
    let u := (torsion X p n k).family
    let low : CenteredFamily X _ := .comap 1 _ (isBalanced_reduction (p := p) le)
    let lift (r : ZMod (p ^ k)) : ZMod (p ^ n) := r.val
    let quotient (d : ZMod (p ^ n)) : ZMod (p ^ n) := (d.val / p ^ k : ℕ)
    have absorbs : u.LeAlong lift 1 := by simpa using leAlong_smul_one le_smul_one lift
    have remainder : u.LeAlong (lift ∘ reduction p k) low := absorbs.comap_right _
    have unseen : u.LeAlong (P k) 0 := le_preimage_iff.1 le_rfl
    have multiple : u.LeAlong (P k ∘ quotient) low := unseen.trans .zero_left
    have division (d) : lift (reduction p k d) + p ^ k • quotient d = d := by
      simp only [lift, quotient, reduction, ZMod.val_natCast, nsmul_eq_mul]
      rw_mod_cast [Nat.mod_add_div, ZMod.natCast_zmod_val]
    change u ≤ CenteredFamily.restrict 1 (reductionHom le)
    rw [restrict_eq_comap (isBalanced_reduction le)]
    exact (remainder.add multiple).congr division
  · have zero : (reductionHom (p := p) le).comp (P k) = 0 := by
      ext1 d
      simp [pow_nsmul_eq_zero, -nsmul_eq_mul, -AddMonoidHom.mk'_apply]
    rw [restrict_restrict, zero, restrict_zero]

end Indicator

open Indicator

theorem DigitProfile.antitone_superlevelSet (a : DigitProfile) (θ : ℝ≥0) :
    Antitone fun i => (a i).superlevelSet θ :=
  fun _ _ le => Profile.superlevelSet_mono (a.antitone le) le_rfl

variable {K : Type} [Field K]

structure SpectralMeasure (W : GaussianModel K) (p : ℕ) [Fact p.Prime] [W.IsModP p] where
  scale : ℝ≥0
  [neZero_scale : NeZero scale]
  part (n : ℕ) :
    BoundedLatticeHom {U : Set ℝ // MeasurableSet U} (Indicator W.M.Filtration (ZMod (p ^ n)))
  val_part n U : val (part n U) = n * (Real.mulHaar.restrict (.Ioc (1 / scale) (p / scale))).real U
  restrict_part_le {k n : ℕ} (g : ZMod (p ^ n) →+ ZMod (p ^ k)) U : (part k U).restrict g ≤ part n U
  step_leastSaturating {n θ} {Y : Indicator W.M.Filtration (ZMod (p ^ n))} (pos : 0 < θ)
    (killed : Y.restrict (nsmulAddMonoidHom p) = ⊥) : (Y.family.leastSaturating p).step θ =
      part n ⟨.Ici (θ / scale), measurableSet_Ici⟩ ⊓ Y

namespace SpectralMeasure

attribute [instance] neZero_scale

variable {W : GaussianModel K} {p : ℕ} [Fact p.Prime] [W.IsModP p] (S : SpectralMeasure W p)
  {i j k n : ℕ} {U U' : ℕ → {U : Set ℝ // MeasurableSet U}} {V : {U : Set ℝ // MeasurableSet U}}

abbrev measure : MeasureTheory.Measure ℝ := Real.mulHaar.restrict (.Ioc (1 / S.scale) (p / S.scale))

local notation "P" k:max => nsmulAddMonoidHom (p ^ k)
local notation "ℓ" => S.measure.real

theorem part_inf_torsion (le : k ≤ n) (U) :
    S.part n U ⊓ .torsion _ p n k = (S.part k U).restrict (reductionHom le) := by
  have disjoint : Disjoint ((S.part k Uᶜ).restrict (reductionHom le)) (S.part n U) :=
    (disjoint_compl_left.map (S.part n)).mono_left (S.restrict_part_le _ Uᶜ)
  rw [torsion_eq_restrict le, ← map_top (S.part k), ← sup_compl_eq_top (x := U), map_sup,
    restrict_sup, inf_comm, sup_inf_assoc_of_le _ (S.restrict_part_le _ U), disjoint.eq_bot,
    sup_bot_eq]

theorem val_part_inf_torsion (le : k ≤ n) (U) :
    val (S.part n U ⊓ .torsion _ p n k) = k * ℓ U := by
  rw [S.part_inf_torsion le, val_restrict (isBalanced_reduction le), S.val_part]

theorem restrict_part_pow (sum : j + k = n) (U) :
    (S.part n U).restrict (P j) = S.part n U ⊓ .torsion _ p n k := by
  have killed : (S.part n U).restrict (P j) ≤ .torsion _ p n k := by
    rw [le_torsion_iff, restrict_nsmul_restrict_nsmul, ← pow_add, restrict_pow_eq_bot sum.ge]
  have nullity : j * ℓ U + val ((S.part n U).restrict (P j)) = (j + k) * ℓ U := by
    subst sum
    simpa [val_part_inf_torsion, S.val_part] using (S.part (j + k) U).val_inf_preimage_add (P j)
  exact eq_of_le_of_val_le (le_inf (restrict_nsmul_le _) killed)
    (by linarith [S.val_part_inf_torsion (show k ≤ n by omega) U])

variable (n U) in
def digitPart : Indicator W.M.Filtration (ZMod (p ^ n)) :=
  ⨅ i, (S.part n (U i)).preimage (P i)

theorem le_digitPart_iff {e} : e ≤ S.digitPart n U ↔ ∀ i, e.restrict (P i) ≤ S.part n (U i) := by
  simp only [digitPart, le_iInf_iff, (gc_restrict_preimage _ _).le_iff_le]

theorem restrict_digitPart_le (le : U i ≤ V) : (S.digitPart n U).restrict (P i) ≤ S.part n V :=
  (S.le_digitPart_iff.1 le_rfl i).trans (OrderHomClass.mono _ le)

theorem digitPart_le_part (le : U 0 ≤ V) : S.digitPart n U ≤ S.part n V := by
  simpa using S.restrict_digitPart_le (n := n) le

theorem part_inf_torsion_le_digitPart (le : ∀ i < k, V ≤ U i) :
    S.part n V ⊓ .torsion _ p n k ≤ S.digitPart n U := by
  refine S.le_digitPart_iff.2 fun i => ?_
  obtain lt | ge := lt_or_ge i k
  · grw [restrict_nsmul_le, inf_le_left, le i lt]
  · obtain ⟨l, rfl⟩ := exists_add_of_le ge
    grw [pow_add, ← restrict_nsmul_restrict_nsmul, restrict_nsmul_le, le_torsion_iff.1 inf_le_right]
    exact bot_le

theorem digitPart_inf : S.digitPart n (U ⊓ U') = S.digitPart n U ⊓ S.digitPart n U' :=
  eq_of_forall_le_iff fun e => by
    simp only [le_inf_iff, le_digitPart_iff, Pi.inf_apply, map_inf, forall_and]

variable (n) in
theorem val_digitPart (anti : Antitone U) :
    val (S.digitPart n U) = ∑ i ∈ .range n, ℓ (U i) := by
  set L := S.digitPart n U
  have step {k} (lt : k < n) :
      val (L.restrict (P k)) - val (L.restrict (P (k + 1))) = ℓ (U k) := by
    have lower : S.part n (U k) ⊓ .torsion _ p n 1 ≤ L.restrict (P k) := by
      obtain ⟨j, sum⟩ : ∃ j, j + k + 1 = n := ⟨n - (k + 1), by omega⟩
      rw [← S.restrict_part_pow sum, pow_add, ← restrict_nsmul_restrict_nsmul,
        S.restrict_part_pow (k := k + 1) sum]
      exact restrict_mono (S.part_inf_torsion_le_digitPart fun i lt => anti (by omega))
    have kernel : L.restrict (P k) ⊓ .torsion _ p n 1 = S.part n (U k) ⊓ .torsion _ p n 1 :=
      (inf_le_inf_right _ (S.restrict_digitPart_le le_rfl)).antisymm (le_inf lower inf_le_right)
    rw [← val_inf_preimage_add _ (P 1), kernel, S.val_part_inf_torsion (by omega),
      restrict_nsmul_restrict_nsmul, ← pow_add]
    simp
  rw [← Finset.sum_congr rfl fun k mem => step (Finset.mem_range.1 mem),
    Finset.sum_range_sub' fun k => val (L.restrict (P k))]
  simp [restrict_pow_eq_bot, val_bot]

variable (n)

theorem exists_step_eq_digitPart (a : DigitProfile) :
    ∃ (x : CenteredFamily W.M.Filtration (ZMod (p ^ n))) (_ : x.IsSelfAbsorbing),
      ∀ θ > 0, x.step θ = S.digitPart n fun i => (a i).superlevelSet θ := by
  let Z (θ) := S.digitPart n fun i => (a i).superlevelSet θ
  have anti : Antitone Z := fun _ _ le =>
    S.le_digitPart_iff.2 fun i => S.restrict_digitPart_le (by gcongr)
  have left (θ) : Tendsto (val ∘ Z) (𝓝[<] θ) (𝓝 (val (Z θ))) := by
    simp only [Z, comp_def, S.val_digitPart n (a.antitone_superlevelSet _)]
    exact tendsto_finsetSum _ fun i _ => (a i).tendsto_measureReal_superlevelSet _ θ
  obtain ⟨ϱ, le⟩ := (a 0).exists_upper_bound
  have empty : (a 0).superlevelSet (ϱ + 1) ≤ ⊥ := fun μ mem => (le_trans mem (le μ)).not_gt (by simp)
  have zero : Z (ϱ + 1) = ⊥ := bot_unique ((S.digitPart_le_part empty).trans_eq (map_bot _))
  exact CenteredFamily.exists_step_eq anti (fun θ _ => left θ) zero

@[irreducible] def filtration (a : DigitProfile) :
    CenteredFamily W.M.Filtration (ZMod (p ^ n)) := (S.exists_step_eq_digitPart n a).choose

instance isSelfAbsorbing_filtration (a : DigitProfile) : (S.filtration n a).IsSelfAbsorbing := by
  unfold filtration
  exact (S.exists_step_eq_digitPart n a).choose_spec.1

theorem step_filtration (a : DigitProfile) {θ} (pos : 0 < θ) :
    (S.filtration n a).step θ = S.digitPart n fun i => (a i).superlevelSet θ := by
  unfold filtration
  exact (S.exists_step_eq_digitPart n a).choose_spec.2 θ pos

variable {σ : Type} [Fintype σ] (A : σ → DigitProfile)

def piFiltration : CenteredFamily W.M.Filtration (σ → ZMod (p ^ n)) :=
  .pi fun α => S.filtration n (A α)

theorem piFiltration_eq_coneSum {E : SampleSpace → σ → ZMod (p ^ n)} (hE : Uniform E) :
    S.piFiltration n A E = coneSum Finset.univ fun α => S.filtration n (A α) (E · α) :=
  CenteredFamily.pi_apply _ hE

end SpectralMeasure

end ModP
