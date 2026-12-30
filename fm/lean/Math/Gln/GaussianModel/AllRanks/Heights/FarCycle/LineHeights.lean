import Gln.GaussianModel.AllRanks.Heights.FarCycle.InvariantValues
import Gln.GaussianModel.AllRanks.Heights.FarHeight.Dilation

noncomputable section

namespace Grand.FarCycle.Base
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Far Lower Finset 𝔸 Real
open GaussianFoundations.Integers (constants)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {N m : ℕ} [HasField N] [rank : Fact (frank N = m + 1)] {κ : Type} [Finite κ] (C : Base W (embeddingInAlgebraicClosure₂ N) (Fin m)) (d : Densities) (i : Fin m) {Λ : ℝ}

theorem one_le_sum (k) : 1 ≤ 1 + ∑ j, NumberField.house (C.fieldDirection k j) := le_add_of_nonneg_right (sum_nonneg fun _ _ => NumberField.house_nonneg _)

def pairs : Ultrafilter ℕ := d.𝒰.bind fun n => (C.𝒱 i).map n.pair

theorem eventually_pairs {P : ℕ → ℕ → Prop} : (∀ᶠ p : ℕ in C.pairs d i, P p.unpair.1 p.unpair.2) ↔ ∀ᶠ n in d.𝒰, ∀ᶠ k in C.𝒱 i, P n k :=
  Iff.trans (b := ∀ᶠ n : ℕ in d.𝒰, ∀ᶠ k in C.𝒱 i, P (n.pair k).unpair.1 (n.pair k).unpair.2) .rfl (by simp)

theorem tendsto_pairs : Tendsto (·.unpair.1) (C.pairs d i : Filter ℕ) d.𝒰 := fun U h =>
  (C.eventually_pairs d i (P := fun n _ => n ∈ U)).2 (Eventually.mono h fun _ m => .of_forall fun _ => m)

def intPoint : IntPoint W N :=
  have t := tendsto_side (N := N) |>.comp (d.tendsto.comp (C.tendsto_pairs d i))
  { 𝒰 := C.pairs d i
    le_atTop := tendsto_atTop_mono (g := id) Nat.unpair_left_le ((C.tendsto_pairs d i).mono_right d.le_atTop)
    pt p := C.point (shrink _ (side N (d.r p.unpair.1))) p.unpair.2
    tendsto := (tendsto_generic_iff W).2 ⟨tendsto_shrink.comp t, .of_forall fun _ => C.isLinear_point (shrink_mem _) _,
      fun K c => (C.eventually_pairs d i (P := fun n k => Set.InjOn (C.point _ k).site (address (shrink _ (side N (d.r n))) ⁻¹' K))).2
        (.of_forall fun n => C.eventually_injOn i (shrink _ (side N (d.r n))) (finite_address _ c)),
      fun t ε p => (C.eventually_pairs d i).2 (.of_forall fun n =>
        (C.tendsto_least i (shrink_mem (side N (d.r n))) t).eventually_le_const (lt_add_of_pos_right _ p))⟩
    side p := side N (d.r p.unpair.1)
    excess p := max (C.unit p.unpair.2) (log (side N (d.r p.unpair.1) * (1 + ∑ j, NumberField.house (C.fieldDirection p.unpair.2 j))))
    α p := C.fieldDirection p.unpair.2
    integral _ := C.isIntegral_fieldDirection _
    pt_eq _ := rfl
    one_le_side _ := one_le_side (d.one_le _)
    one_le_excess _ := le_max_of_le_left (C.one_le _)
    le_exp _ := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (zero_le_one.trans (one_le_side (d.one_le _)))).trans <|
      (le_exp_log _).trans (exp_le_exp.2 (le_max_right ..))
    tendsto_side := t
    tendsto_excess := tendsto_atTop_mono (fun _ => le_max_left ..) <| tendsto_atTop.2 fun b =>
      (C.eventually_pairs d i (P := fun _ k => b ≤ C.unit k)).2 (.of_forall fun _ => (C.tendsto_unit i).eventually_ge_atTop b) }

abbrev line : FarHeight W N := (C.intPoint d i).far

theorem size_line (φ : Test (Fin N) ℝ) : ((C.line d i).rho 0 φ).Size (5 * ∫ u, |φ u|) 0 :=
  IntPoint.size_rho _ (fun p => (le_mul_of_one_le_right ((C.line d i).side_pos p).le (C.one_le_sum p.unpair.2)).trans <|
    (le_exp_log _).trans (exp_le_exp.2 (le_max_right ..))) φ

theorem unit_line : ∀ᶠ p : ℕ in C.pairs d i, (C.line d i).unit p = d.r p.unpair.1 * C.unit p.unpair.2 :=
  ((C.eventually_pairs d i).2 (.of_forall fun n => C.slack_fieldDirection i (zero_le_one.trans (one_le_side (N := N) (d.one_le n))))).mono fun p h =>
  congrArg₂ _ (side_pow (d.pos _)) <| max_eq_left <| by
    have := one_le_side (N := N) (d.one_le p.unpair.1)
    have := C.one_le_sum p.unpair.2
    rwa [log_le_iff_le_exp (by positivity)]

variable {C d i} {y : ℕ → ℕ → L.Sub κ}

theorem tendsto_tilt {Y : ℕ → (C.M i).Sub κ} {Z} (h : ∀ n, (C.limit i).To (y n) (Y n)) (z : (C.line d i).limit.To (fun p => y p.unpair.1 p.unpair.2) Z) (l : 0 ≤ Λ) :
    Tendsto (fun n => tiltHt (Λ * d.r n) (Y n) / d.r n) d.𝒰 (𝓝 (tiltHt Λ Z)) := (closed_nhds_basis _).tendsto_right_iff.2 fun U ⟨u, c⟩ => by
  refine ((C.eventually_pairs d i).1 ?_).mono fun n => c.mem_of_tendsto ((ModelUltralimit.tendsto_tiltHt (h n) (mul_nonneg l (d.pos n).le)).div_const _)
  filter_upwards [ModelUltralimit.tendsto_tiltHt z l u, C.unit_line d i] with p h e
  rwa [mul_assoc, div_div, mul_comm (C.unit _), ← e]

variable [NeZero m]

theorem to_line {Y : ℕ → C.Φ.Sub κ} {A} (h : ∀ n, (C.limit i).To (y n) (C.emb i (Y n))) (e : (C.isGeneric d).emb A = ulim d.𝒰 Y) :
    (C.line d i).limit.To (fun p => y p.unpair.1 p.unpair.2) ((C.line d i).emb A) :=
  FarHeight.to_emb_iff.2 <| IsGeneric.emb_eq_of_le _ fun f => le_of_forall_gt_imp_ge_of_dense fun t l => by
    rw [← (C.isGeneric d).gap_emb, e] at l
    rw [GenericPoint.const, ← SitedFieldEmbedding.ulim_const_eq_udiag_comp]
    exact le_of_tendsto (f.tendsto_gap _ _ _ _) <| (C.eventually_pairs d i).2 <|
      ((f.tendsto_gap d.𝒰 _ (C.modelAt <| d.r ·) Y).eventually_lt_const l).mono fun n l => (C.tendsto_gap i _ (h n) f).eventually_le_const l

variable [HasCopies L] (C d)

theorem hasHeights : C.cycle.HasHeights d fun i => (C.line d i).height := fun i _ _ A Λ l => by
  choose y h using fun n => (C.limit i).exists_to (C.emb i (C.val A (d.r n)))
  exact tendsto_tilt h (to_line h (C.emb_val A d)) l

theorem imitates {x : ℕ → InvertibleMatrixClass C.Φ} {δ : ℕ → Pos} {z : ℕ → (MvRationalFunctions (Fld N) (Fin m))ˣ} {ρ : ∀ i, InvertibleMatrixClass (C.line d i).world}
    (near : ∀ᶠ n in d.𝒰, ∀ i, (InvertibleMatrixClass.emb (C.emb i) (x n) / C.scal (δ n) i (z n)).Size 1 0)
    (h : letI ν (p : ℕ) := powAt τ (embeddingInAlgebraicClosure₂ N) (C.ev (z p.unpair.1) p.unpair.2) (δ p.unpair.1)
      ∀ i, ∃ D, (C.line d i).IsNumber ν D ∧ (matrixClass ((C.line d i).number ν) / ρ i).Size 0 0) : C.cycle.Imitates d (fun i => (C.line d i).height) x ρ := by
  intro u a close i ε l
  obtain ⟨D, num, agree⟩ := h i
  choose y h using fun n => (C.limit i).exists_to (C.emb i (a n).1.graph)
  have t := tendsto_tilt (fun n => ModelUltralimit.to_natural₂ (·.relSymm.relComp ·) (by simp) (C.to_power (δ n) i (z n)) (h n))
    (ModelUltralimit.to_natural₂ (·.relSymm.relComp ·) (by simp) num.to_number (to_line h ((C.emb_val u.graph d).trans (ultralimit_eq_iff.2 close).symm))) zero_le_one
  have e {Ω M : Lin} [Tensor Ω] [World M] (σ : SitedFieldEmbedding Ω M) (a : Auto Ω) {ν : Auto M} (o : On ∅ ν.1.graph) Λ :
      tiltHt Λ (ν.1.graph.relSymm.relComp (σ a.1.graph)) = (InvertibleMatrixClass.emb σ (matrixClass a) / matrixClass ν).tilt Λ := by
    rw [div_eq_inv_mul, ← matrixClass_inv, InvertibleMatrixClass.emb_matrixClass, ← matrixClass_mul_of_scalar (Auto.inv_mem o), InvertibleMatrixClass.tilt_matrixClass, Auto.graph_mul, Auto.graph_inv, Auto.graph_hom]
  have tri {M : Lin} [World M] {X Y Z : InvertibleMatrixClass M} {s Λ} (l : 0 ≤ Λ) (h : (Y / Z).Size s 0) : (X / Z).tilt Λ ≤ (X / Y).tilt Λ + s := by
    obtain ⟨s, δ, y, e⟩ := (X / Y).exists_tilt l
    linarith [(y.trans h).tilt_le l]
  simp only [InvertibleMatrixClass.graph, e _ _ num.on_number, e _ _ (C.on_power ..), InvertibleMatrixClass.matrixClass_rep, one_mul] at t
  replace l : (InvertibleMatrixClass.emb (C.line d i).emb u / ρ i).tilt 1 < ε := InvertibleMatrixClass.map_toPartialFieldEmb (C.line d i).emb u ▸ l
  filter_upwards [near, (t.add (d.tendsto.const_div_atTop 1)).eventually_le_const (u := ε)
    (by linarith [tri (X := InvertibleMatrixClass.emb (C.line d i).emb u) zero_le_one (inv_div _ (ρ i) ▸ agree.inv)])] with n near le
  rw [← add_div, div_le_iff₀ (d.pos n)] at le
  refine (InvertibleMatrixClass.tilt_emb (C.emb i) ..).ge.trans ((tri (Z := InvertibleMatrixClass.emb (C.emb i) (x n)) (d.pos n).le (by simpa using! (near i).inv)).trans le |>.trans_eq' ?_)
  rw [← (x n).matrixClass_rep]; simp only [div_eq_mul_inv, map_mul, ← matrixClass_inv, InvertibleMatrixClass.emb_matrixClass, map_inv]

end Grand.FarCycle.Base
