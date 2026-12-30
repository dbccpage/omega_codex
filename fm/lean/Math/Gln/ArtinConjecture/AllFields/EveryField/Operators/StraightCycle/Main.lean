import Gln.ArtinConjecture.AllFields.EveryField.Operators.StraightCycle.QuadraticForms
import Gln.ArtinConjecture.AllFields.EveryField.Operators.StraightCycle.ThetaForm
import Gln.ArtinConjecture.AllFields.EveryField.Operators.StraightCycle.CubicalCocycles
noncomputable section
open MeasureTheory Function Matrix Filter Topology NumberField
open scoped Classical
namespace ArtinAllFields.EF.Op.StraightCycle
open ArtinSoluble.L.Op (IsThetaAdmissible frac IsForm gauss_cob gauss_degenerate)
open ArtinSoluble.L.Op.Th (orth orth_eq ae_orth countable)
open ArtinSoluble.Z.K (herm gauss)
attribute [local instance] countable
variable {k L I D Y : Type} [Field k] [NumberField k] [Fintype L] [DecidableEq L] [Nontrivial L] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {σ : k →+* ℂ} {δ : D → I → k} (G : CurvedCycle.Data L σ δ) (o : L ⊕ I ⊕ I ≃ D ⊕ L) (c : ℝ) (π : Ord (D ⊕ L))
local notation "J" => L ⊕ I ⊕ I

def wt (T : Set L) (j : J) : ℝ := if OccursInForm T j then 1 else 0

theorem mix_univ (A : J → Matrix J J ℂ) : mix (wt .univ) A = 0 := by simp [mix, wt, OccursInForm]

theorem isForm_wt {c} (c0 : 0 < c) (T τ) : IsForm σ (ker k I T) (mix (wt T) (sq G c τ)) :=
  isForm G c0 T (fun j => by unfold wt; positivity) (fun j => by simp [wt]) τ

theorem gauss_zero {H : J → Matrix J J ℂ} (j) (h : H j = 0) : gauss H (frac σ G.ϕ G.P G.R) = 0 :=
  (gauss_eq (.refl J) H).trans (by simp [thetaTerm_eq_zero _ h])

def simplex (c : Y → ℝ) (τ : Y → D → ℝ) (H : D ⊕ L → Y × Set L) : ℂ :=
  gauss (fun j => mix (wt (H (o j)).2) (sq G (c (H (o j)).1) (τ (H (o j)).1))) (frac σ G.ϕ G.P G.R)

theorem alt_simplex (c : Y → ℝ) (τ) : Alt (simplex G o c τ) := fun H π => by
  rw [← Equiv.Perm.sign_permCongr o.symm, simplex, simplex, ← gauss_perm]; simp

def box (c : Y → ℝ) (τ : Y → D → ℝ) (v : Set D → Y) : ℂ := flags (simplex G o c τ) fun T => (v (.inl ⁻¹' T), .inr ⁻¹' T)

theorem box_period (c : Y → ℝ) (τ) (d : D) {v w : Set D → Y} (h : ∀ T, c (w T) = c (v T) ∧ τ (w T) = τ (v T) + (Pi.single d 1 : D → ℝ)) : box G o c τ w = box G o c τ v := by
  simp only [box, flags, simplex, h, gauss_period]

theorem straight_box : G.straight c = Equiv.Perm.sign ((o.symm.trans (Fintype.equivFin _ |>.trans (finCongr (Fintype.card_congr o)))).trans (Fintype.equivFin _).symm) •
    box G o (fun _ => c) id (·.indicator 1) := by
  refine cube_flags (alt_simplex G o _ _) _ _ fun T hT => ?_
  simp only [simplex, Equiv.trans_apply, o.symm_apply_apply, finCongr_apply, Fin.val_cast]
  rw [← Fintype.card_congr o] at hT ⊢
  generalize Fintype.equivFin J = e
  generalize Fintype.card J = n at e hT
  rw [List.ofFn_succ', List.concat_eq_append, susp, List.dropLast_concat]
  split_ifs with h
  · congr 1; funext j
    have := not_forall.1 (List.forall_mem_ofFn_iff.1 h.1 (e j))
    rw [show List.getD _ (e j).1 ∅ = T (e j) by simp]
    refine form_eq G c ?_ _
    rintro (_ | _ | _) <;> simp [wt, sc, OccursInForm] at this ⊢
    exacts [by simp only [← not_exists, ite_not], fun h => (not_forall.2 this h).elim]
  obtain ⟨j, hj⟩ := not_forall_not.1 fun k => h ⟨List.forall_mem_ofFn_iff.2 k, .univ, by simp [hT]⟩
  refine (gauss_zero G (e.symm j) ?_).symm
  rw [e.apply_symm_apply, show Sum.inr ⁻¹' T j = .univ from Set.eq_univ_of_forall hj, mix_univ]

def vx (v : Set D → D → ℝ) (n : ℕ) : Matrix J J ℂ := mix (wt {i | π (.inr i) < n}) (sq G c (v {d | π (.inl d) < n}))

def rows (h τ : D → ℝ) : D ⊕ L → Matrix J J ℂ
  | .inl d => mix (wt {i | π (.inr i) < π (.inl d)}) (dq G c d (h d) (τ + {e | π (.inl e) < π (.inl d)}.indicator h))
  | .inr a => mix (wt {i | π (.inr i) < π (.inr a)} - wt {i | π (.inr i) ≤ π (.inr a)}) (sq G c (τ + {e | π (.inl e) < π (.inr a)}.indicator h))

theorem box_eq (v) : box G o (fun _ => c) id v = ∑ π : Ord (D ⊕ L), ∫ t, ∑' l, tm σ G.ϕ G.P G.R o (mix t (vx G c π v <| π ·)) (vx G c π v <| π ·) l ∂orth _ :=
  Finset.sum_congr rfl fun π _ => gauss_eq o (vx G c π v <| π ·)

def dens (h τ : D → ℝ) (t : D ⊕ L → ℝ) := tm σ G.ϕ G.P G.R o (mix t fun x => vx G c π (τ + ·.indicator h) (π x)) (rows G c π h τ)

theorem box_dens (h τ : D → ℝ) : box G o (fun _ => c) id (τ + ·.indicator h) =
    (∏ d, (h d : ℂ)) * ((-1) ^ Fintype.card D * ∑ π, ∫ t, ∑' l, dens G o c π h τ t l ∂orth _) := by
  rw [← mul_assoc, show (∏ d, (h d : ℂ)) * (-1) ^ Fintype.card D = ∏ x : D ⊕ L, x.elim (fun d => -(h d : ℂ)) 1 by simp [Finset.prod_neg, mul_comm]]
  simp only [box_eq, Finset.mul_sum, ← integral_const_mul, ← tsum_mul_left]
  refine Finset.sum_congr rfl fun π _ => congrArg _ (funext fun t => tsum_congr (tm_eq_prod_mul_tm_of_differences o π _ _ ?_ (fun x => ?_) _))
  · simp only [vx, Fin.is_lt, Set.setOf_true, mix_univ]
  simp only [vx, Nat.lt_succ_iff, ← Fin.lt_def, ← Fin.le_def]
  rcases x with d | a
  · have : {e | π (.inl e) ≤ π (.inl d)} = insert d {e | π (.inl e) < π (.inl d)} := by ext; simp [le_iff_eq_or_lt]
    rw [this, indicator_insert, ← add_assoc, mix_sq_add]
    simp [rows, le_iff_eq_or_lt]
  · simp [rows, le_iff_eq_or_lt, mix_eq, sub_smul, -Fintype.sum_sum_type]

def limit (τ : D → ℝ) (s : L → ℝ) (w : D → J → ℝ) : ℂ := ∑' l, tm σ G.ϕ G.P G.R o (mix (extendedWeights s) (sq G c τ))
  (Sum.elim (fun d => mix (w d) (dq G c d 0 τ)) fun i => mix (fun j => if extendedWeights s j = s i then 1 else 0) (sq G c τ)) l

theorem dens_zero (τ t) (ht : ∀ x, 0 < t x) :
    ∑' l, dens G o c π 0 τ t l = limit G o c τ (cumulativeSum π t <| .inr ·) fun d j => if cumulativeSum π t (.inl d) ≤ extendedWeights (cumulativeSum π t <| .inr ·) j then 1 else 0 := by
  refine tsum_congr (congrFun (congrArg₂ (tm σ G.ϕ G.P G.R o) ?_ (funext fun x => ?_)))
  · simp only [vx, Set.indicator_zero', add_zero, mix_eq, Finset.smul_sum, smul_smul, ← Fin.lt_def, ← cumulativeSum_lt_iff π ht, wt, on_lt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨i, h⟩ := exists_extendedWeights_eq (cumulativeSum π t <| .inr ·) j
    simp only [h _ fun _ _ => id, cumulativeSum_le_iff π ht, ← Finset.sum_smul, mul_ite, mul_one, mul_zero]
    rw [cumulativeSum, Finset.sum_filter]
  rcases x with d | a <;> simp only [rows, Set.indicator_zero', add_zero, Sum.elim_inl, Sum.elim_inr] <;> congr 1 <;> funext j <;>
    simp only [Pi.sub_apply, ← cumulativeSum_lt_iff π ht, ← cumulativeSum_le_iff π ht, wt, on_lt, on_le]
  grind

variable (hk : Module.finrank ℚ k = 2) (hσ : ¬ ComplexEmbedding.IsReal σ) {c}
include hk hσ

theorem closed_box (c : Y → ℝ) (c0 : ∀ y, 0 < c y) (τ) : Closed (box G o c τ) := by
  refine closed_flags (alt_simplex G o c τ) (fun H x h => ?_) (fun H i h => gauss_degenerate (fun _ => isForm_wt G (c0 _) _ _) ?_ _) fun H m ne =>
    gauss_cob hk hσ (o.trans (Fintype.equivFin _)) (fun i => isForm_wt G (c0 (H i).1) (H i).2 (τ (H i).1)) (admissible_kernels_of_chain G (fun x y => (le_total x y).imp (m ·) (m ·)) ne) _ _
  · exact gauss_zero G (o.symm x) (by simp [h, mix_univ])
  · exact (Submodule.ne_bot_iff _).2 ⟨Pi.single (.inl i) 1, (Submodule.mem_iInf _).2 fun x j l => Pi.single_eq_of_ne (by rintro rfl; exact l (h _)) _, by simp⟩

theorem box_move (c0 : 0 < c) (τ : D → ℝ) : box G o (fun _ => c) id (τ + ·.indicator 1) = box G o (fun _ => 1) id (·.indicator 1) := by
  refine sub_eq_zero.1 ((closed_box G o hk hσ (fun y : Set.Ioi (0 : ℝ) × _ => y.1) (·.1.2) Prod.snd (fun T => (⟨1, by simp⟩, T.indicator 1))
    fun T => (⟨c, c0⟩, τ + T.indicator 1)).trans (Fintype.sum_eq_zero _ fun d => sub_eq_zero.2 (box_period G o _ _ d fun T => ?_)))
  unfold side; split_ifs <;> simp [indicator_insert, add_assoc]

theorem dominated_thetaTerm_vertex [TopologicalSpace Y] (c0 : 0 < c) {v : Y → Set D → D → ℝ} {A : Y → D ⊕ L → Matrix J J ℂ} (cv : ∀ T, Continuous (v · T)) (cA : ∀ x, Continuous (A · x))
    (z : ∀ x, {i | π (.inr i) < π x} = .univ → ∀ y, A y x = 0) : Dom fun y t => tm σ G.ϕ G.P G.R o (mix t fun x => vx G c π (v y) (π x)) (A y) := by
  by_cases! h : ∃ x, {i | π (.inr i) < π x} = .univ
  · obtain ⟨x, h⟩ := h
    simpa only [thetaTerm_eq_zero o (z x h _)] using Dom.zero
  refine dominated_thetaTerm o hk hσ (U := fun x => ker k I {i | π (.inr i) < π x}) (fun x => (continuous_sq G c _).comp' (cv _)) cA (fun x y => isForm_wt G c0 _ _) ?_
    (admissible_kernels_of_chain G (fun x y => (le_total (π x) (π y)).imp (fun h _ => h.trans_lt') fun h _ => h.trans_lt') h)
  exact le_bot_iff.1 (iInf_le_of_le (π.symm ⟨0, Fintype.card_pos⟩) (by simp [ker_empty]))

theorem dom_dens [TopologicalSpace Y] (c0 : 0 < c) {h τ : Y → D → ℝ} (a : Continuous h) (b : Continuous τ) : Dom fun y => dens G o c π (h y) (τ y) := by
  have cv (T : Set D) : Continuous fun y => τ y + T.indicator (h y) := b.add (continuous_pi fun d => by unfold Set.indicator; split_ifs <;> fun_prop)
  refine dominated_thetaTerm_vertex G o π hk hσ c0 cv ?_ ?_ <;> rintro (d | i)
  · exact continuous_mix_formDerivative G c (by fun_prop) (cv _) _ _
  · exact (continuous_sq G c _).comp' (cv _)
  · intro e y; rw [rows, e, mix_univ]
  · exact fun e => (lt_irrefl (π (.inr i)) (e.ge (Set.mem_univ i))).elim

theorem box_limit (c0 : 0 < c) : box G o (fun _ => 1) id (·.indicator 1) = (-1) ^ Fintype.card D * ∫ τ in Set.Icc 0 1, ∑ π, ∫ t, ∑' l, dens G o c π 0 τ t l ∂orth _ := by
  have := (closed_box G o hk hσ (fun _ => c) (fun _ => c0) id).density (fun v d => box_period G o _ _ d fun _ => ⟨rfl, rfl⟩) (fun v => ?ct) ?cM (box_dens G o c)
  case ct =>
    simp only [box_eq]
    exact continuous_finsetSum _ fun π _ => Dom.continuous (dominated_thetaTerm_vertex G o π hk hσ c0 (by fun_prop) (fun x => (continuous_sq G c _).comp' (by fun_prop))
      fun x e y => by simp only [vx, ← Fin.lt_def, e, mix_univ])
  case cM => unfold uncurry; exact continuous_const.fun_mul (continuous_finsetSum _ fun π _ => (dom_dens G o π hk hσ c0 continuous_fst continuous_snd).continuous)
  simp only [box_move G o hk hσ c0, integral_const_mul] at this
  exact Eq.trans (by simp [Measure.real, Real.volume_Icc_pi]) this

theorem integral_limit (c0 : 0 < c) (τ) {s : L → ℝ} (inj : Injective s) (s0 : ∀ i, 0 < s i) :
    ∫ y, limit G o c τ s (fun d j => if y d ≤ extendedWeights s j then 1 else 0) ∂orth D = G.theta c o (Sum.elim τ s) := by
  have w0 (j : J) : 0 < extendedWeights s j := (exists_extendedWeights_eq s j).elim fun i h => (s0 i).trans_eq (h s fun _ _ => id).symm
  have a := isForm G c0 ∅ (fun j => (w0 j).le) (by simp [(w0 _).ne', OccursInForm]) τ
  have b := admissible_kernels_of_chain G (T := fun _ : Unit => ∅) (by simp) fun _ => Set.empty_ne_univ
  rw [ker_empty] at a b
  rw [Set.range_const] at b
  unfold limit CurvedCycle.Data.theta
  rw [integral_thetaTerm o (summable_thetaTerm₂ o hk hσ a b) _ fun j => (w0 j).le]
  refine tsum_congr fun l => ?_
  simp only [fderiv_u G c _ τ inj, u_eq, tm, herm, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr]
  ring

theorem limit_curveThetaIntegral (c0 : 0 < c) : ∫ τ in Set.Icc 0 1, ∑ π, ∫ t, ∑' l, dens G o c π 0 τ t l ∂orth _ = G.curveThetaIntegral c o := by
  have i (π) := (dom_dens G o π hk hσ c0 (continuous_const (y := 0)) continuous_id').integrable
  have := sum_chambers (fun τ y => limit G o c τ (y <| .inr ·) fun d j => if y (.inl d) ≤ extendedWeights (y <| .inr ·) j then 1 else 0) i
  rw [this (dens_zero G o c), CurvedCycle.Data.curveThetaIntegral, ← orth_eq (I := L)]
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine setIntegral_congr_ae ArtinSoluble.L.Op.Th.measurableSet_orth (ae_injective.mono fun s inj s0 => ?_)
  exact congrArg (integral _) (funext fun τ => integral_limit G o hk hσ c0 τ inj s0)

theorem straight_eq : ∃ e : ℤˣ, ∀ (δ : D → I → k) (G : CurvedCycle.Data L σ δ), ∀ c > 0, G.curveThetaIntegral c o = e • G.straight 1 :=
  ⟨_, fun δ G c c0 => eq_inv_smul_iff.2 ((mul_smul _ ((-1 : ℤˣ) ^ Fintype.card D) _).trans
    ((straight_box G o 1).trans (congrArg _ (by simp [box_limit G o hk hσ c0, limit_curveThetaIntegral G o hk hσ c0, Units.smul_def]))).symm)⟩

end ArtinAllFields.EF.Op.StraightCycle
