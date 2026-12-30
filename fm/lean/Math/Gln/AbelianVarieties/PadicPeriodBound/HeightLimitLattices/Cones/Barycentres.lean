import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.FamilySystems
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ValuedLattices.Folner
import Gln.AbcConjecture.Foundations.Preliminaries.Filtrations.LayerCake

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
open WF ValLat Hadamard MeasureTheory Finset
namespace Gr
variable {L : Type} [RkLat L]

theorem val_four {x x' p p' : L} (h : p ≤ p') : val (x ⊓ p) + val (x' ⊓ p') ≤ val (x ⊓ x' ⊓ p) + val ((x ⊔ x') ⊓ p') := by
  have m := ValLat.modular (x ⊓ p) (x' ⊓ p')
  have a : val ((x ⊓ p) ⊔ (x' ⊓ p')) ≤ val ((x ⊔ x') ⊓ p') :=
    val_mono (sup_le (inf_le_inf le_sup_left h) (inf_le_inf_right _ le_sup_right))
  have b : val ((x ⊓ p) ⊓ (x' ⊓ p')) ≤ val (x ⊓ x' ⊓ p) :=
    val_mono (le_inf (inf_le_inf inf_le_left inf_le_left) (inf_le_left.trans inf_le_right))
  linarith

theorem dist_four (x x' : Fil L) {p p' : Fil L} (h : p ≤ p') :
    dist (x ⊓ x') p ^ 2 + dist (x ⊔ x') p' ^ 2 ≤ dist x p ^ 2 + dist x' p' ^ 2 := by
  have I : ∀ x y : Fil L, IntegrableOn (fun r => Fil.ell x y r + Fil.ell y x r) (Set.Ioi 0) :=
    fun x y => (Fil.integrableOn_ell x y).add (Fil.integrableOn_ell y x)
  simp only [FamT.dist_sq']
  rw [← mul_add, ← mul_add, ← integral_add (I _ _) (I _ _), ← integral_add (I _ _) (I _ _)]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ((I _ _).add (I _ _)) ((I _ _).add (I _ _)) measurableSet_Ioi
    fun r hr => ?_) zero_le_two
  have J := fun x y : Fil L => Fil.integrable_rel x y r (le_of_lt hr)
  have h₁ : Fil.ell (x ⊓ x') p r + Fil.ell (x ⊔ x') p' r ≤ Fil.ell x p r + Fil.ell x' p' r := by
    simp only [Fil.ell]
    rw [← integral_add (J _ _) (J _ _), ← integral_add (J _ _) (J _ _)]
    refine integral_mono ((J _ _).add (J _ _)) ((J _ _).add (J _ _)) fun a => ?_
    simp only [rel, Fil.inf_step, Fil.sup_step]
    linarith [val_four (x := x.step a) (x' := x'.step a) (h (a - r)), ValLat.modular (x.step a) (x'.step a)]
  have h₂ : Fil.ell p (x ⊓ x') r + Fil.ell p' (x ⊔ x') r ≤ Fil.ell p x r + Fil.ell p' x' r := by
    simp only [Fil.ell]
    rw [← integral_add (J _ _) (J _ _), ← integral_add (J _ _) (J _ _)]
    refine integral_mono ((J _ _).add (J _ _)) ((J _ _).add (J _ _)) fun a => ?_
    simp only [rel, Fil.inf_step, Fil.sup_step, inf_comm (p.step a), inf_comm (p'.step a)]
    linarith [val_four (x := x.step (a - r)) (x' := x'.step (a - r)) (h a)]
  linarith

theorem dist_shift (z p : Fil L) (s t : ℝ) : dist (z.addConst s) (p.addConst t) ^ 2 =
    dist z p ^ 2 + 2 * (s - t) * (z.mean - p.mean) + (s - t) ^ 2 * mass L := by
  simp only [dist_sq_eq, ← coneInner_self, Fil.inner_addConst_left, Fil.inner_addConst_right, Fil.mean_addConst]
  ring

variable {ι : Type} [Fintype ι] {w : ι → ℝ} (w0 : ∀ i ∈ (univ : Finset ι), 0 ≤ w i) (w1 : ∑ i, w i = 1) [Nonempty (Fil L)]
include w0 w1
theorem bary_mono {p q : ι → Fil L} (h : ∀ i, p i ≤ q i) : bary univ w p ≤ bary univ w q := by
  have a := bary_spec univ w p w0 w1 (bary univ w p ⊓ bary univ w q)
  have b := bary_spec univ w q w0 w1 (bary univ w p ⊔ bary univ w q)
  have c := sum_le_sum (s := univ) fun i hi =>
    mul_le_mul_of_nonneg_left (dist_four (bary univ w p) (bary univ w q) (h i)) (w0 i hi)
  simp only [mul_add, sum_add_distrib] at c
  have d := sq_nonneg (dist (bary univ w p ⊔ bary univ w q) (bary univ w q))
  exact inf_eq_left.1 (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))))
theorem bary_shift (q : ι → Fil L) (t : ι → ℝ) :
    bary univ w (fun i => (q i).addConst (t i)) = (bary univ w q).addConst (∑ i, w i * t i) := by
  set s := ∑ i, w i * t i with hs
  have k : ∀ z : Fil L, ∑ i, w i * dist (z.addConst s) ((q i).addConst (t i)) ^ 2 = ∑ i, w i * dist z (q i) ^ 2 +
      ∑ i, w i * (-2 * (s - t i) * (q i).mean + (s - t i) ^ 2 * mass L) := fun z => by
    have : ∑ i, w i * (2 * (s - t i) * z.mean) = 2 * z.mean * (s * ∑ i, w i - ∑ i, w i * t i) := by
      rw [mul_sum, ← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [w1, mul_one, sub_self, mul_zero] at this
    rw [← add_zero (_ + _), ← this, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [dist_shift]; ring
  set β := bary univ w fun i => (q i).addConst (t i)
  have a := bary_spec univ w (fun i => (q i).addConst (t i)) w0 w1 ((bary univ w q).addConst s)
  have b := bary_spec univ w q w0 w1 (β.addConst (-s))
  have c := k (β.addConst (-s))
  rw [Fil.addConst_addConst, neg_add_cancel, Fil.addConst_zero] at c
  have d := sq_nonneg (dist (β.addConst (-s)) (bary univ w q))
  rw [k] at a
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))).symm
omit w0 w1 [Nonempty (Fil L)]

theorem le_addConst_of_clip_eq {A : ℝ≥0} {x y : Fil L} (hx : x.clip A = x) (hy : y.clip A = y) : x ≤ y.addConst (2 * A) := fun a => by
  rw [Fil.addConst_step, ← hx, ← hy, Fil.step_clip_eq_ite, Fil.step_clip_eq_ite]
  have := A.2
  by_cases h : a ≤ A
  · rw [if_pos (show a - 2 * A ≤ -A by linarith)]; exact le_top
  · rw [if_neg (fun l => h (by change (0 : ℝ) ≤ A at this; linarith)), if_neg h]; exact bot_le

theorem folner_ord {n : ℕ} (e : (Fin n → ℤ) → LengthPreservingMonotoneMap L L) (inf : ∀ a, (e a).Inf)
    (add' : ∀ a b z, (e (a + b)).f z = (e a).f ((e b).f z)) (e0 : ∀ z, (e 0).f z = z) {A : ℝ≥0} {p : Fil L}
    (hp : p.clip A = p) (m R : ℕ) : ∃ κ : Fil L,
    (∀ δ, (∀ a : Fin n → ℤ, (∀ i, |a i| ≤ m) → dist ((e a).fil p) p ≤ δ) → dist κ p ≤ δ) ∧
    ∀ a : Fin n → ℤ, (∀ i, |a i| ≤ R) → (e a).fil κ ≤ κ.addConst (n * (R * (2 * A / (m + 1)))) := by
  haveI : Nonempty (Fil L) := ⟨p⟩
  let s := fun a => (e a).fil
  have add : ∀ a b x, s (a + b) x = s a (s b x) := fun a b x => Fil.ext (funext fun _ => add' _ _ _)
  have s0 : ∀ x, s 0 x = x := fun x => Fil.ext (funext fun _ => e0 _)
  have sm : ∀ a x y t, x ≤ Fil.addConst y t → s a x ≤ (s a y).addConst t := fun a x y t h b => (e a).f.monotone (h b)
  have cl : ∀ a, (s a p).clip A = s a p := fun a => (Fil.mapVal_clip_comm _ _ _ A p).symm.trans (congrArg (s a) hp)
  let V := Fin n → Fin (m + 1)
  let up : V → Fin n → ℤ := fun v j => (v j : ℕ)
  have cpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  let w : V → ℝ := fun _ => 1 / Fintype.card V
  have w0 : ∀ v ∈ (univ : Finset V), 0 ≤ w v := fun _ _ => by positivity
  have w1 : ∑ v, w v = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  let κ := bary univ w fun v => s (up v) p
  refine ⟨κ, fun δ hδ' => ?_, fun a ha => ?_⟩
  · have hδ : 0 ≤ δ := dist_nonneg.trans (hδ' 0 fun i => by simp)
    have b1 : ∀ v, dist p (s (up v) p) ≤ δ := fun v => dist_comm p _ ▸ hδ' _ fun j => by
      have := (v j).2
      simp only [up, Nat.abs_cast]; omega
    have h := bary_spec univ w (fun v => s (up v) p) w0 w1 p
    have h' : ∑ v, w v * dist p (s (up v) p) ^ 2 ≤ ∑ v, w v * δ ^ 2 := Finset.sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (b1 v) 2) (w0 v hv)
    rw [← Finset.sum_mul, w1, one_mul] at h'
    have h'' : 0 ≤ ∑ v, w v * dist κ (s (up v) p) ^ 2 :=
      Finset.sum_nonneg fun v hv => mul_nonneg (w0 v hv) (sq_nonneg _)
    rw [dist_comm]
    exact (abs_le_of_sq_le_sq' (by linarith) hδ).2
  set c : ℝ := 2 * A / (m + 1) with hc
  have c0 : 0 ≤ c := by positivity
  let D : (Fin n → ℤ) → ℝ → Prop := fun a t => s a κ ≤ κ.addConst t
  have Da : ∀ a b t u, D a t → D b u → D (a + b) (t + u) := fun a b t u h k x => by
    rw [add, ← Fil.addConst_addConst]
    exact (sm a _ _ _ k x).trans (h _)
  have Dm : ∀ a t u, t ≤ u → D a t → D a u := fun a t u l h x => (h x).trans (κ.anti (sub_le_sub_left l x))
  have D0 : D 0 0 := by simp only [D, s0, Fil.addConst_zero, le_refl]
  have gen : ∀ i, D (Pi.single i 1) c ∧ D (-Pi.single i 1) c := fun i => by
    have e1 : bary univ w (fun v => s (up (Pi.single i 1 + v)) p) = κ :=
      bary_equiv univ w (fun v => s (up v) p) w0 w1 univ (Equiv.addLeft (Pi.single i 1 : V)) (by simp)
    have e2 : s (Pi.single i 1) κ = bary univ w fun v => s (Pi.single i 1 + up v) p := by
      simp only [add]; exact map_bary univ w (fun v => s (up v) p) w0 w1 (LengthPreservingMonotoneMap.iso (inf _)).1
    let t : V → ℝ := fun v => 2 * A * if v i = Fin.last m then 1 else 0
    have ht : ∀ v : V, s (Pi.single i 1 + up v) p ≤ (s (up (Pi.single i 1 + v)) p).addConst (t v) ∧
        s (up (Pi.single i 1 + v)) p ≤ (s (Pi.single i 1 + up v) p).addConst (t v) := fun v => by
      by_cases hv : v i = Fin.last m
      · simp only [t, if_pos hv, mul_one]
        exact ⟨le_addConst_of_clip_eq (cl _) (cl _), le_addConst_of_clip_eq (cl _) (cl _)⟩
      · have : up (Pi.single i 1 + v) = Pi.single i 1 + up v := by
          funext j
          by_cases hj : j = i
          · subst hj
            have := Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hv)
            change (((Pi.single j 1 : V) j + v j : Fin (m + 1)) : ℕ) = (Pi.single j 1 : Fin n → ℤ) j + (v j : ℕ)
            rw [Pi.single_eq_same, Pi.single_eq_same, add_comm 1 (v j), this]
            push_cast; ring
          · change (((Pi.single i 1 : V) j + v j : Fin (m + 1)) : ℕ) = (Pi.single i 1 : Fin n → ℤ) j + (v j : ℕ)
            rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, zero_add, zero_add]
        simp only [t, if_neg hv, mul_zero, this, Fil.addConst_zero, le_refl, and_self]
    have st : ∑ v, w v * t v = c := by
      have k := folner_count i (Fin.last m)
      rw [Fintype.card_fin] at k
      simp only [w, t, ← Finset.mul_sum]
      rw [hc, eq_div_iff (by positivity), mul_assoc, mul_assoc (2 * (A : ℝ)), ← Nat.cast_add_one]
      erw [k]
      change 1 / (Fintype.card V : ℝ) * (2 * A * (Fintype.card V : ℝ)) = _
      field_simp
    have h₁ := bary_mono w0 w1 fun v => (ht v).1
    have h₂ := bary_mono w0 w1 fun v => (ht v).2
    rw [bary_shift w0 w1, st, e1, ← e2] at h₁ h₂
    have h₃ := sm (-Pi.single i 1) _ _ _ h₂
    rw [← add, neg_add_cancel, s0] at h₃
    exact ⟨h₁, h₃⟩
  have pw : ∀ b, D b c → ∀ k : ℕ, D (k • b) (k * c) := fun b h k => by
    induction k with
    | zero => simpa using D0
    | succ k ih => rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]; exact Da _ _ _ _ ih h
  have one : ∀ i, D (Pi.single i (a i)) (R * c) := fun i => by
    have l : ((a i).natAbs : ℝ) * c ≤ R * c := mul_le_mul_of_nonneg_right (by
      have := ha i; rw [← Int.natCast_natAbs] at this; exact_mod_cast this) c0
    refine Dm _ _ _ l ?_
    rcases Int.natAbs_eq (a i) with h | h
    · convert pw _ (gen i).1 (a i).natAbs using 1
      rw [← Pi.single_smul, nsmul_eq_mul, mul_one, ← h]
    · convert pw _ (gen i).2 (a i).natAbs using 1
      rw [smul_neg, ← Pi.single_smul, nsmul_eq_mul, mul_one, ← Pi.single_neg, ← h]
  have all : ∀ u : Finset (Fin n), D (∑ i ∈ u, Pi.single i (a i)) (u.card * (R * c)) := fun u => by
    induction u using Finset.induction_on with
    | empty => simpa using D0
    | insert i u hi ih =>
      rw [sum_insert hi, card_insert_of_notMem hi, Nat.cast_succ, add_mul, one_mul, add_comm (_ * _)]
      exact Da _ _ _ _ (one i) ih
  have := all univ
  rwa [Finset.univ_sum_single, card_univ, Fintype.card_fin] at this

theorem spanGoal : SpanGoal := by
  intro 𝒰 T _ N _ U W _ Φ Ψ n e ϱ ϱ' x inf add e0 hϱ ui fx le
  have key : ∀ A : ℝ≥0, Φ.fil ((U.lim x).clip A) = Ψ.fil ((U.lim x).clip A) := fun A => by
    have cc : ∀ j, ((x j).clip A).clip A = (x j).clip A := fun j => Fil.ext (funext fun a => by
      simp only [Fil.step_clip_eq_ite]; split_ifs <;> rfl)
    choose κ h₁ h₂ using fun j => folner_ord (e j) (inf j) (add j) (e0 j) (cc j) (ϱ' j) (ϱ j)
    have up : Fil.UniformlySquareIntegrable 𝒰 fun j => (x j).clip A := .of_bounded A (.of_forall cc)
    have nr : ∀ ε > 0, ∀ᶠ j in (𝒰 : Filter ℕ), dist (κ j) ((x j).clip A) ≤ ε := fun ε hε => (fx ε hε).mono fun j h =>
      h₁ j ε fun a ha => by
        rw [show (e j a).fil ((x j).clip A) = ((e j a).fil (x j)).clip A from Fil.mapVal_clip_comm _ _ _ _ _]
        exact ((Fil.lipschitzWith_one_clip A).dist_le_mul _ _).trans (by simpa using h a ha)
    have uκ : Fil.UniformlySquareIntegrable 𝒰 κ := .of_near fun ε hε => ⟨_, up, nr ε hε⟩
    have e₁ : U.lim κ = (U.lim x).clip A := by
      rw [← U.lim_clip ui]
      exact eq_of_forall_dist_le fun ε hε => le_of_tendsto (U.tendsto_dist uκ up) (nr ε hε)
    have ht : Tendsto (fun j => (n : ℝ) * (ϱ j * (2 * A / (ϱ' j + 1)))) 𝒰 (𝓝 0) := by
      refine squeeze_zero (fun j => by positivity) (fun j => ?_) (by simpa using hϱ.const_mul (n * (2 * (A : ℝ))))
      rw [show (n : ℝ) * (ϱ j * (2 * A / (ϱ' j + 1))) = n * (2 * A) * (ϱ j / (ϱ' j + 1)) by ring]
      gcongr; linarith
    obtain ⟨uz, e₂⟩ := U.lim_addConst uκ ht
    rw [Fil.addConst_zero] at e₂
    have an : ∀ y : ∀ j, Fil (T j), Antitone fun b => U.cls fun j => (y j).step b :=
      fun y _ _ h => OrderHomClass.mono U.cls fun j => (y j).anti h
    refine Fil.ext (funext fun a => eq_of_le_of_val_le ?_ (by rw [LengthPreservingMonotoneMap.fil_step, LengthPreservingMonotoneMap.fil_step, Φ.hv, Ψ.hv]))
    rw [LengthPreservingMonotoneMap.fil_step, LengthPreservingMonotoneMap.fil_step, ← e₁]
    conv_rhs => rw [← e₂]
    rw [U.lim_step uκ, U.lim_step uz, map_biInf Φ.f.monotone Φ.hv (an _), map_biInf Ψ.f.monotone Ψ.hv (an _)]
    exact iInf₂_mono fun b _ => le _ _ fun j a ha => h₂ j a ha b
  exact tendsto_nhds_unique ((Φ.lip.continuous.tendsto _).comp (Fil.tendsto_clip _))
    (((Ψ.lip.continuous.tendsto _).comp (Fil.tendsto_clip _)).congr fun A => (key A).symm)

end Gr
end HeightLimitLattices
