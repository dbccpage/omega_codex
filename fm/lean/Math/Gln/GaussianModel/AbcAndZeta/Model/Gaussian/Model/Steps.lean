import Gln.GaussianModel.AbcAndZeta.Foundations.Place.GenericFibre
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Degree.Realization

open ValuedModule RankModule PlaceModule MetricLattice Filter Topology Discrete
open scoped NNReal

noncomputable section

namespace Gaussian.IsConvexDegree

variable {O ρ κ : Type} [CommRing O] [Fintype ρ] [Fintype κ]
  {J : LabelledMatrixFun O (PartitionProfile × ℝ)} (hJ : IsConvexDegree J)

local notation "U" => lattice hJ
local notation "B" => PlaceModule.ball (place hJ)

theorem layer_mem_uIcc (g n) {a b c} (mem : c ∈ segment ℝ a b) : layer 0 n (U (frame g c)) ∈
    Set.uIcc (layer 0 n (U (frame g a))) (layer 0 n (U (frame g b))) := by
  let W (a) := U (frame g a)
  have meet : (W a ⊔ B n Unit) ⊓ (W b ⊔ B n Unit) ≤ W c ⊔ B n Unit := by
    simpa only [frame_zero, lattice_zero_neg, sup_comm] using
      hJ.sup_inf_sup_le_of_mem_segment g (0, -n) mem
  have join : B 0 Unit ⊓ W c ≤ B 0 Unit ⊓ W a ⊔ B 0 Unit ⊓ W b := by
    simpa only [frame_zero, lattice_zero_neg] using
      hJ.inf_le_inf_sup_inf_of_mem_segment g (0, -0) mem
  constructor
  · simpa [layer_eq, ← inf_inf_distrib_left] using inf_le_of_right_le meet
  · simpa [layer, ← sup_sup_distrib_right] using le_sup_of_le_left join

theorem antitone_layer (p n) : Antitone fun ξ : ℝ≥0 => layer 0 n (U (ξ • p)) := fun η ξ le => by
  obtain ⟨θ, hθ, rfl⟩ : ∃ θ ≤ 1, θ * ξ = η := ⟨η / ξ, div_le_one_of_le₀ le bot_le,
    div_mul_cancel_of_imp fun zero => (le.trans_eq zero).antisymm bot_le⟩
  obtain ⟨g, a, eq⟩ := exists_frame (ξ • p)
  have mem : θ • a ∈ segment ℝ (0, -0) a :=
    ⟨1 - θ, θ, by simpa, θ.2, by simp, by simp [Prod.ext_iff, NNReal.smul_def]⟩
  have largest : layer 0 n (U (ξ • p)) ≤ layer 0 n (B 0 Unit) :=
    (layer_mem_Icc ..).2.trans (le_sup_of_le_left (by simp))
  have between : layer 0 n (B 0 Unit) ⊓ layer 0 n (U (ξ • p)) ≤ layer 0 n (U ((θ * ξ) • p)) := by
    simpa only [frame_zero, frame_smul, eq, lattice_zero_neg, smul_smul]
      using (hJ.layer_mem_uIcc g n mem).1
  exact (le_inf largest le_rfl).trans between

def stepLattice (p : PartitionProfile × ℝ) (n : ℕ) : hJ.place.Sub Unit :=
  limUnder atTop fun ξ : ℝ≥0 => layer 0 n (U (ξ • p))

variable {n : ℕ}

theorem tendsto_layer (p n) :
    Tendsto (fun ξ : ℝ≥0 => layer 0 n (U (ξ • p))) atTop (𝓝 (hJ.stepLattice p n)) :=
  tendsto_nhds_limUnder
    (exists_tendsto_of_antitone (hJ.antitone_layer p n) fun _ => val_mono (layer_mem_Icc ..).1)

theorem stepLattice_le (p n) (ξ : ℝ≥0) : hJ.stepLattice p n ≤ layer 0 n (U (ξ • p)) :=
  (hJ.antitone_layer p n).le_of_tendsto (hJ.tendsto_layer p n) ξ

theorem monotone_stepLattice (x) : Monotone (hJ.stepLattice ⟨x, ·⟩ n) := fun _ _ le =>
  le_of_tendsto_of_tendsto' (hJ.tendsto_layer ..) (hJ.tendsto_layer ..) fun ξ =>
    (isLax_layer ..).monotone (hJ.lattice_mono _ (smul_le_smul_of_nonneg_left le ξ.2))

theorem le_stepLattice {S : hJ.place.Sub Unit} {x α}
    (le : ∀ β > α, S ≤ hJ.stepLattice (x, β) n) : S ≤ hJ.stepLattice (x, α) n := by
  refine ge_of_tendsto' (hJ.tendsto_layer _ n) fun ξ => ?_
  have lattice : Continuous fun β => U (ξ • (x, β)) := by
    simpa [hJ.twist_lattice, Function.comp_def] using!
      (continuous_twist_left (U (ξ • x, 0))).comp (continuous_const_mul (ξ : ℝ)).neg
  have limit : ContinuousWithinAt (fun β => layer 0 n (U (ξ • (x, β)))) (Set.Ioi α) α :=
    ((continuous_layer 0 n).comp lattice).continuousWithinAt
  exact ge_of_tendsto limit
    (eventually_nhdsWithin_of_forall fun β lt => (le β lt).trans (hJ.stepLattice_le _ n ξ))

theorem stepLattice_add_mem_uIcc (g a b n) : hJ.stepLattice (frame g (a + b)) n ∈
    Set.uIcc (hJ.stepLattice (frame g a) n) (hJ.stepLattice (frame g b) n) := by
  have mem (ξ : ℝ≥0) : ξ • (a + b) ∈ segment ℝ ((2 * ξ) • a) ((2 * ξ) • b) :=
    ⟨2⁻¹, 2⁻¹, by simp, by simp, by norm_num, by simp [NNReal.smul_def, smul_smul]⟩
  let V (a) (ξ : ℝ≥0) := layer 0 n (U (ξ • frame g a))
  have between (ξ) : V (a + b) ξ ∈ Set.uIcc (V a (2 * ξ)) (V b (2 * ξ)) := by
    simpa only [frame_smul] using hJ.layer_mem_uIcc g n (mem ξ)
  have limit (a) : Tendsto (V a <| 2 * ·) atTop (𝓝 (hJ.stepLattice (frame g a) n)) :=
    (hJ.tendsto_layer ..).comp (tendsto_id.const_mul_atTop two_pos)
  exact ⟨le_of_tendsto_of_tendsto' ((limit a).inf_nhds (limit b)) (hJ.tendsto_layer ..)
      (between · |>.1),
    le_of_tendsto_of_tendsto' (hJ.tendsto_layer ..) ((limit a).sup_nhds (limit b)) (between · |>.2)⟩

theorem isRay_stepLattice (p : PartitionProfile × ℝ) : IsRay (hJ.stepLattice p) := by
  obtain ⟨x, α⟩ := p
  refine fun (s, l) => funext fun n => ?_
  let V (β) := hJ.stepLattice (x, β)
  show layer s n (V α (s + n + l)) = V α n
  let top (ξ : ℝ≥0) (γ) := layer 0 n (U (ξ • x, γ))
  have mono (ξ) : Monotone (top ξ) := (isLax_layer ..).monotone.comp (hJ.lattice_mono _)
  have step (β) : Tendsto (fun ξ => top ξ (ξ * β)) atTop (𝓝 (V β n)) := hJ.tendsto_layer (x, β) n
  have raised (ξ : ℝ≥0) : layer s n (layer 0 (s + n + l) (U (ξ • (x, α)))) = top ξ (ξ * α + s) := by
    rw [layer_layer _ le_self_add]
    simp [top, layer, twist_lattice, NNReal.smul_def]
  have limit : Tendsto (fun ξ => top ξ (ξ * α + s)) atTop (𝓝 (layer s n (V α (s + n + l)))) :=
    (((continuous_layer s n).tendsto _).comp (hJ.tendsto_layer ..)).congr raised
  have lower : V α n ≤ layer s n (V α (s + n + l)) := le_of_tendsto_of_tendsto' (step α) limit
    fun ξ => mono ξ (le_add_of_nonneg_right s.cast_nonneg)
  have upper (β) (lt : β > α) : layer s n (V α (s + n + l)) ≤ V β n := by
    have gap : Tendsto (fun ξ : ℝ≥0 => ξ * (β - α)) atTop atTop :=
      (NNReal.tendsto_coe_atTop.2 tendsto_id).atTop_mul_const (sub_pos.2 lt)
    exact le_of_tendsto_of_tendsto limit (step β) <|
      (gap.eventually_ge_atTop s).mono fun ξ far => mono ξ (by linarith)
  exact (hJ.le_stepLattice upper).antisymm lower

def step (p : PartitionProfile × ℝ) : hJ.place.genericFibre.Sub Unit :=
  ⟨_, hJ.isRay_stepLattice p⟩

theorem step_smul (g : PartitionProfile.Symmetry) (p : PartitionProfile × ℝ) :
    hJ.step (g • p.1, p.2) = (hJ.action.genericFibre g).app (hJ.step p) := by
  let a := hJ.action
  have layers (n) (ξ : ℝ≥0) :
      (a.hom g).app (layer 0 n (U (ξ • p))) = layer 0 n (U (ξ • (g • p.1, p.2))) := by
    simp [a, Action.app_layer, action_lattice, smul_comm g]
  exact Subtype.ext <| funext fun n => Tendsto.limUnder_eq <|
    (((a.hom g).continuous_app.tendsto _).comp (hJ.tendsto_layer p n)).congr (layers n)

theorem step_nnreal_smul {c : ℝ≥0} (hc : c ≠ 0) (p) : hJ.step (c • p) = hJ.step p := by
  refine Subtype.ext (funext fun n => Tendsto.limUnder_eq ?_)
  simpa only [smul_smul, mul_comm c] using!
    (hJ.tendsto_layer p n).comp (tendsto_id.const_mul_atTop hc.bot_lt)

theorem step_add_mem_uIcc (g a b) :
    hJ.step (frame g (a + b)) ∈ Set.uIcc (hJ.step (frame g a)) (hJ.step (frame g b)) :=
  have law := hJ.stepLattice_add_mem_uIcc g a b
  Set.mem_uIcc_of_apply ray_le_iff.symm ⟨fun n => (law n).1, fun n => (law n).2⟩

theorem top_le_step_zero : ⊤ ≤ hJ.step 0 :=
  ray_le_iff.2 fun n => ge_of_tendsto' (hJ.tendsto_layer 0 n) fun ξ => le_sup_of_le_left <|
    le_inf le_rfl (by simpa using! (hJ.lattice_zero_neg 0).ge)

theorem pairDegree_sub_le (p) (n : ℕ) :
    pairDegree J p (0, 0) - pairDegree J p (0, -n) ≤ n * (1 - dim (hJ.step p)) := by
  have degree (m : ℕ) : val (U p ⊔ B m Unit) = pairDegree J p (0, -m) := by
    rw [← lattice_zero_neg, val_lattice_sup_lattice]
  have le := calc n * (dim (hJ.step p) - 1)
    _ = val (hJ.stepLattice p n) := by simpa using! (val_ray (hJ.step p) n).symm
    _ ≤ val (layer 0 n (U p)) := by simpa using val_mono (hJ.stepLattice_le p n 1)
    _ = pairDegree J p (0, -n) - pairDegree J p (0, 0) := by
        rw [val_layer, degree, degree, zero_add, Nat.cast_zero, neg_zero]
  linarith

variable (v : Matrix ρ κ O) (p : κ → PartitionProfile × ℝ)

theorem tendsto_residueLength [DecidableEq ρ] [DecidableEq κ] {d : ρ → ℕ} (le : ∀ j, d j ≤ n) :
    let degree (u : Matrix ρ κ O) (ξ : ℝ≥0) :=
      borderedDegree J (.fromRows 1 u) (Sum.elim (ξ • p) (0, -d ·))
    Tendsto (degree v - degree 0) atTop (𝓝 (residueLength (.box (hJ.step <| p ·)) v n d)) := by
  intro degree
  let D := Sub.box fun j => B (d j) Unit
  have deep : B n ρ ≤ D :=
    (ball_eq_box _).trans_le (Sub.box_mono fun j => ball_antitone (mod_cast le j))
  let length (X : κ → hJ.place.Sub Unit) := val ((Sub.box X).mapSup v D) - val D
  have layers (ξ : ℝ≥0) := calc length fun i => layer 0 n (U (ξ • p i))
    _ = val ((B 0 κ ⊓ .box fun i => U (ξ • p i)).mapSup v D) - val D := by
        simp only [length, layer, Nat.cast_zero, neg_zero, twist_zero, ← Sub.box_sup_box,
          ← Sub.box_inf_box, ← ball_eq_box, sup_ball_mapSup _ _ deep]
    _ = degree v ξ - degree 0 ξ := by
        simpa only [Function.comp_def, lattice_zero_neg] using!
          hJ.val_ball_inf_mapSup v (ξ • p) (0, -d ·)
  have continuous : Continuous length := by fun_prop
  have box : (Sub.box (hJ.step <| p ·)).1 n = .box fun i => hJ.stepLattice (p i) n :=
    (isLax_ray n).map_box _
  rw [residueLength, box]
  exact ((continuous.tendsto _).comp (tendsto_pi_nhds.2 fun i => hJ.tendsto_layer (p i) n)).congr
    layers

theorem _root_.Gaussian.IsGaussianDegree.residueLength_eq_mul (hJ : IsGaussianDegree J)
    (ne : n ≠ 0) :
    residueLength (.box (hJ.step <| p ·)) v n = n * dim (Sub.span v fun i => hJ.step (p i)) := by
  classical
  let length (n) := residueLength (.box (hJ.step <| p ·)) v n
  let degree (n : ℕ) (u : Matrix ρ κ O) (ξ : ℝ≥0) :=
    borderedDegree J (.fromRows 1 u) (Sum.elim (ξ • p) fun _ => (0, -n))
  have limit (n) : Tendsto (degree n v - degree n 0) atTop (𝓝 (length n)) :=
    hJ.tendsto_residueLength v p fun _ => le_refl n
  have homogeneous (n : ℕ) (ne : n ≠ 0) (u ξ) : degree n u (n * ξ) = n * degree 1 u ξ :=
    .trans (congrArg (J _) (by simp [funext_iff, mul_smul, NNReal.smul_def]))
      (hJ.homogeneous (Matrix.bordered_mulVec_surjective _) n (by positivity) _)
  have linear (n : ℕ) (ne : n ≠ 0) : length n = n * length 1 := by
    have kroneckerWithIdentity : Tendsto (fun ξ => (degree n v - degree n 0) (n * ξ)) atTop (𝓝 (length n)) :=
      (limit n).comp (tendsto_id.const_mul_atTop (by positivity))
    exact tendsto_nhds_unique (kroneckerWithIdentity.congr (by simp [homogeneous n ne, mul_sub]))
      ((limit 1).const_mul _)
  have rate : Tendsto (fun m => length m / m) atTop (𝓝 (length 1)) :=
    tendsto_nhds_of_eventually_eq ((eventually_ne_atTop 0).mono fun m ne => by
      simp [linear m ne, ne])
  exact (linear n ne).trans (congrArg _ (tendsto_nhds_unique rate (tendsto_residueLength_div ..)))

end Gaussian.IsConvexDegree
