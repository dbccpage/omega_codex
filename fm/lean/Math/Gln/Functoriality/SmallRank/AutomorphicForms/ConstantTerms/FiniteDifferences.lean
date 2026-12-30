import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Embeddings
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.GeneralLinearStatements
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductFormula
section
open MeasureTheory Filter
noncomputable section
namespace SymplecticTransfer.IteratedFiniteDifferences
section alg
variable {X X' G G' : Type} [AddCommGroup X] [AddCommGroup X'] [AddCommGroup G] [AddCommGroup G']
def dl (Y : X) (f : X → G) : X → G := fun x => f (x + Y) - f x
def DD (l : List X) (f : X → G) : X → G := l.foldr dl f
@[simp] theorem iteratedDifference_nil (f : X → G) : DD [] f = f := rfl
theorem iteratedDifference_cons (Y : X) (l : List X) (f : X → G) : DD (Y :: l) f = dl Y (DD l f) := rfl
theorem iteratedDifference_difference (Y : X) (l : List X) (f : X → G) : DD l (dl Y f) = dl Y (DD l f) := by
  induction l with
  | nil => rfl
  | cons Z l ih =>
    rw [iteratedDifference_cons, ih, iteratedDifference_cons]
    funext x
    simp only [dl, add_right_comm x Z Y]; abel
theorem iteratedDifference_comp₂ (L : X →+ X') (z : X') (T : G →+ G') (φ : X' → G) (l : List X) (x : X) :
    DD l (fun x => T (φ (z + L x))) x = T (DD (l.map L) φ (z + L x)) := by
  induction l generalizing x with
  | nil => rfl
  | cons Z l ih => simp only [List.map_cons, iteratedDifference_cons, dl, ih, map_add, map_sub, add_assoc]
end alg
theorem iteratedDifference_eq_zero_of_ball {X G : Type} [SeminormedAddCommGroup X] [AddCommGroup G] {f : X → G} {ε : ℝ}
    (l : List X) (hl : ∀ Y ∈ l, ‖Y‖ ≤ ε) (r : ℝ) (h : ∀ x, ‖x‖ ≤ r + l.length * ε → f x = 0) :
    ∀ x, ‖x‖ ≤ r → DD l f x = 0 := by
  induction l generalizing r with
  | nil => intro x hx; exact h x (by simpa using hx)
  | cons Z l ih =>
    intro x hx
    have hZ := hl Z (by simp)
    have := ih (fun Y hY => hl Y (by simp [hY])) (r + ε) fun x hx => h x (by
      simp only [List.length_cons]; push_cast; linarith)
    rw [iteratedDifference_cons, dl, this _ ((norm_add_le _ _).trans (by linarith)),
      this _ (by linarith [norm_nonneg Z]), sub_zero]
theorem iteratedDifference_integral₂ {X Ω : Type} [AddCommGroup X] [MeasurableSpace Ω] {μ : Measure Ω}
    {k : X → Ω → ℂ} (hk : ∀ x, Integrable (k x) μ) (l : List X) (x : X) :
    Integrable (fun h => DD l (k · h) x) μ ∧
      DD l (fun x => ∫ h, k x h ∂μ) x = ∫ h, DD l (k · h) x ∂μ := by
  induction l generalizing x with
  | nil => exact ⟨hk x, rfl⟩
  | cons Z l ih =>
    simp only [iteratedDifference_cons, dl]
    exact ⟨(ih _).1.sub (ih _).1, by rw [(ih _).2, (ih _).2, integral_sub (ih _).1 (ih _).1]⟩
theorem mean_zero {X Ω : Type} [AddCommGroup X] [MeasurableSpace Ω] {ν : Measure Ω} {E : Set Ω}
    (hE : ν E = 1) {S : Set X} {x : Ω → X} (hx : ∀ u ∈ E, x u ∈ S) (M : ℝ) (j : ℕ) :
    ∀ f : X → ℂ, (∀ Z, IntegrableOn (fun u => f (Z + x u)) E ν ∧ ∫ u in E, f (Z + x u) ∂ν = 0) →
      (∀ l : List X, l.length = j → (∀ Y ∈ l, Y ∈ S) → ‖DD l f 0‖ ≤ M) → ‖f 0‖ ≤ M := by
  induction j with
  | zero => intro f _ h; exact h [] rfl (by simp)
  | succ j ih =>
    intro f hf h
    have h1 : ∀ Y ∈ S, ‖dl Y f 0‖ ≤ M := fun Y hY => ih _ (fun Z => by
      have e : (fun u => dl Y f (Z + x u)) = fun u => f (Z + Y + x u) - f (Z + x u) := by
        funext u; simp only [dl, add_right_comm Z Y]
      rw [e]
      exact ⟨(hf _).1.sub (hf _).1, by rw [integral_sub (hf _).1 (hf _).1, (hf _).2, (hf _).2, sub_zero]⟩)
      fun l hl hS => by
        rw [iteratedDifference_difference, ← iteratedDifference_cons]
        exact h _ (by simp [hl]) (by simpa using ⟨hY, hS⟩)
    have hfin : ν E < ⊤ := by simp [hE]
    have h2 := norm_setIntegral_le_of_norm_le_const (f := fun u => f (0 + x u) - f 0) hfin
      fun u hu => h1 _ (hx u hu)
    rw [integral_sub (hf 0).1 (integrableOn_const hfin.ne), (hf 0).2] at h2
    simpa [Measure.real, hE] using h2
section calc_
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
theorem iteratedDifference_contDiff {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : X → G}
    (h : ContDiff ℝ (⊤ : ℕ∞) φ) (l : List X) :
    ContDiff ℝ (⊤ : ℕ∞) (DD l φ) ∧ fderiv ℝ (DD l φ) = DD l (fderiv ℝ φ) := by
  induction l with
  | nil => exact ⟨h, rfl⟩
  | cons Z l ih =>
    have h1 : ContDiff ℝ (⊤ : ℕ∞) fun x => DD l φ (x + Z) := ih.1.comp (contDiff_id.add contDiff_const)
    refine ⟨h1.sub ih.1, funext fun x => ?_⟩
    rw [iteratedDifference_cons, iteratedDifference_cons, dl, ← ih.2, ← fderiv_comp_add_right]
    exact fderiv_sub (h1.differentiable (by simp) x) (ih.1.differentiable (by simp) x)
theorem norm_iteratedDifference_le [ProperSpace X] (j : ℕ) : ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
    (φ : X → G), ContDiff ℝ (⊤ : ℕ∞) φ → ∀ R : ℝ, ∃ C, 0 ≤ C ∧ ∀ (ε : ℝ) (l : List X) (x : X),
      0 ≤ ε → ε ≤ R → l.length = j → (∀ Y ∈ l, ‖Y‖ ≤ ε) → ‖x‖ ≤ R → ‖DD l φ x‖ ≤ C * ε ^ j := by
  induction j with
  | zero =>
    intro G _ _ φ h R
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : X) R).exists_bound_of_continuousOn
      h.continuous.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun ε l x _ _ hl _ hx => ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 hl
    simpa using Or.inl (hC x (by simpa using hx))
  | succ j ih =>
    intro G _ _ φ h R
    obtain ⟨C, hC0, hC⟩ := ih _ (fderiv ℝ φ) (h.fderiv_right (m := (⊤ : ℕ∞)) (by simp)) (2 * R)
    refine ⟨C, hC0, fun ε l x h0 hε hl hY hx => ?_⟩
    obtain ⟨Z, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    have hZ := hY Z (by simp)
    have := (convex_closedBall (0 : X) (2 * R)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := DD l φ) (C := C * ε ^ j) (x := x) (y := x + Z)
      (fun y _ => (iteratedDifference_contDiff h l).1.differentiable (by simp) y)
      (fun y hy => by
        rw [(iteratedDifference_contDiff h l).2]
        exact hC ε l y h0 (by linarith) (by simpa using hl) (fun Y h => hY Y (by simp [h]))
          (by simpa using hy))
      (by simp; linarith) (by simp; linarith [norm_add_le x Z])
    rw [iteratedDifference_cons, dl]
    refine this.trans ?_
    rw [add_sub_cancel_left, pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hZ (by positivity)
end calc_
end SymplecticTransfer.IteratedFiniteDifferences
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.IteratedFiniteDifferences
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F]
theorem norm_pow_ideal (v : Pl F) (e : ℕ) : ∀ b ∈ v.asIdeal ^ e, ‖toV v ((b : 𝓞 F) : F)‖ ≤ (qv v)⁻¹ ^ e := by
  induction e with
  | zero => intro b _; simpa using norm_toCompletion_integer_le_one b
  | succ e ih =>
    intro b hb
    rw [pow_succ] at hb
    refine Submodule.mul_induction_on hb (fun m hm k hk => ?_) fun x y hx hy => ?_
    · push_cast
      rw [map_mul, norm_mul, pow_succ]
      exact mul_le_mul (ih m hm) ((norm_lt_one_iff _).1 ((norm_toCompletion_lt_one_iff₂ k).2 hk)) (norm_nonneg _)
        (pow_pos (inv_residueCard_pos₂ v) _).le
    · push_cast
      rw [map_add]; exact norm_add_le_of_le_local hx hy
theorem exists_den (x : (v : Pl F) → Fv F v) (hx : ∀ᶠ v in cofinite, ‖x v‖ ≤ 1) :
    ∃ d : 𝓞 F, d ≠ 0 ∧ ∀ v, ‖toV v (d : F) * x v‖ ≤ 1 := by
  classical
  choose d hd0 hd using fun v : Pl F => exists_small v ‖x v‖
  let P := Set.Finite.toFinset hx
  refine ⟨∏ v ∈ P, d v, Finset.prod_ne_zero_iff.2 fun v _ => hd0 v, fun v => ?_⟩
  by_cases hv : v ∈ P
  · rw [← Finset.prod_erase_mul P d hv]
    push_cast
    rw [map_mul, norm_mul, norm_mul, mul_assoc]
    refine mul_le_one₀ ?_ (by positivity) (hd v)
    have := norm_toCompletion_integer_le_one (v := v) (∏ u ∈ P.erase v, d u)
    push_cast at this; exact this
  · rw [norm_mul]
    exact mul_le_one₀ (norm_toCompletion_integer_le_one _) (norm_nonneg _) (by simpa [P] using hv)
theorem strong_approx (x : (v : Pl F) → Fv F v) (hx : ∀ᶠ v in cofinite, ‖x v‖ ≤ 1)
    (T : Finset (Pl F)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : F, (∀ v ∈ T, ‖x v - toV v q‖ ≤ ε) ∧ ∀ v ∉ T, ‖x v - toV v q‖ ≤ 1 := by
  classical
  obtain ⟨d, d0, hd⟩ := exists_den x hx
  have d0' : (d : F) ≠ 0 := by exact_mod_cast d0
  have dpos (v : Pl F) : 0 < ‖toV v (d : F)‖ := norm_pos_iff.2 ((map_ne_zero _).2 d0')
  have hfin : {v : Pl F | v.asIdeal ∣ Ideal.span {d}}.Finite :=
    Ideal.finite_factors (by simpa using d0)
  let T' := T ∪ hfin.toFinset
  have δpos (v : Pl F) : 0 < min ε 1 * ‖toV v (d : F)‖ := mul_pos (lt_min hε one_pos) (dpos v)
  choose a ha using fun v : Pl F => exists_int_approx (hd v) (δpos v)
  choose e he using fun v : Pl F => exists_pow_lt_of_lt_one (δpos v) (inv_residueCard_lt_one₂ v)
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := T') (fun v => v.asIdeal) e
    (fun v _ => v.prime) (fun v _ w _ h h' => h (HeightOneSpectrum.ext h')) fun v => a v.1
  have key (v : Pl F) : ‖x v - toV v ((y : F) / d)‖ * ‖toV v (d : F)‖ =
      ‖toV v (d : F) * x v - toV v (y : F)‖ := by
    rw [← norm_mul, sub_mul, ← map_mul, div_mul_cancel₀ _ d0', mul_comm]
  have h1 (v : Pl F) (hv : v ∈ T') : ‖x v - toV v ((y : F) / d)‖ ≤ min ε 1 := by
    refine le_of_mul_le_mul_right ?_ (dpos v)
    rw [key]
    have := (norm_pow_ideal v _ _ (hy v hv)).trans (he v).le
    push_cast at this
    rw [map_sub] at this
    simpa using norm_sub_le_of_le_local (ha v).le this
  refine ⟨y / d, fun v hv => (h1 v (Finset.mem_union_left _ hv)).trans (min_le_left _ _), fun v _ => ?_⟩
  by_cases hv : v ∈ T'
  · exact (h1 v hv).trans (min_le_right _ _)
  · have : ¬ ‖toV v (d : F)‖ < 1 := fun h => hv (Finset.mem_union_right _ (by
      simpa using (norm_toCompletion_lt_one_iff₂ d).1 h))
    have e1 : ‖toV v (d : F)‖ = 1 := le_antisymm (norm_toCompletion_integer_le_one d) (not_lt.1 this)
    have := key v
    rw [e1, mul_one] at this
    rw [this]; exact norm_sub_le_of_le_local (hd v) (norm_toCompletion_integer_le_one y)
variable [IsTotallyReal F] {S0 : Finset (Pl F)}
variable (F S0) in
abbrev AA := RR F S0 × Af F S0
variable (S0) in
def toAdeles : F →+* AA F S0 := (toSemilocalRing F S0).prod (toFiniteAdelesAway F S0)
def adeleFinitePart (x : AA F S0) : AA F S0 := ((0, x.1.2), x.2)
def adeleOfInfinitePart (x : InfinitePlace F → ℝ) : AA F S0 := ((x, 0), 0)
theorem continuous_adeleFinitePart : Continuous (adeleFinitePart : AA F S0 → _) := by unfold adeleFinitePart; fun_prop
theorem inf_add_fin (x : AA F S0) : adeleOfInfinitePart x.1.1 + adeleFinitePart x = x := by simp [adeleOfInfinitePart, adeleFinitePart]
theorem nhds_fin {N : Set (AA F S0)} (hN : N ∈ 𝓝 0) : ∃ (T : Finset (Pf F S0)) (ε : ℝ), 0 < ε ∧
    ∀ z : AA F S0, (∀ v, ‖z.1.2 v‖ ≤ ε) → (∀ v ∈ T, ‖finiteAdeleEval v z.2‖ ≤ ε) → (∀ v, ‖finiteAdeleEval v z.2‖ ≤ 1) →
      adeleFinitePart z ∈ N := by
  classical
  let V : Finset (Pf F S0) × ℕ → Set (AA F S0) := fun p =>
    Metric.closedBall (0 : RR F S0) (1 / (p.2 + 1 : ℝ)) ×ˢ
      ((IntegralFiniteAdeles₃ F S0 : Set (Af F S0)) ∩ ⋂ v ∈ p.1, {z | ‖finiteAdeleEval v z‖ ≤ 1 / (p.2 + 1 : ℝ)})
  have hc (p) : IsCompact (V p) := (isCompact_closedBall _ _).prod (isCompact_integralFiniteAdeles₃.inter_right
    (isClosed_biInter fun v _ => isClosed_le (continuous_finiteAdeleEval v).norm continuous_const))
  have hm : ∀ {a b : ℕ}, a ≤ b → 1 / (b + 1 : ℝ) ≤ 1 / (a + 1 : ℝ) := fun h =>
    Nat.one_div_le_one_div h
  have hmono : ∀ p p', p ≤ p' → V p' ⊆ V p := fun p p' h z hz => ⟨Metric.closedBall_subset_closedBall
      (hm h.2) hz.1, hz.2.1, Set.mem_iInter₂.2 fun v hv =>
        le_trans (show ‖finiteAdeleEval v z.2‖ ≤ _ from Set.mem_iInter₂.1 hz.2.2 v (h.1 hv)) (hm h.2)⟩
  obtain ⟨p, hp⟩ := exists_subset_nhds_of_isCompact' (V := V) (U := N)
    (fun p p' => ⟨p ⊔ p', hmono _ _ le_sup_left, hmono _ _ le_sup_right⟩) hc (fun p => (hc p).isClosed)
    <| mem_nhdsSet_iff_forall.2 fun z hz => by
      have z0 (r : ℝ) (h : ∀ k : ℕ, r ≤ 1 / (k + 1 : ℝ)) : r ≤ 0 :=
        ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat h
      have : z = 0 := Prod.ext
        (norm_le_zero_iff.1 (z0 _ fun k => by simpa using (Set.mem_iInter.1 hz (∅, k)).1))
        (finiteAdelesAway_ext fun v => by
          rw [Prod.snd_zero, map_zero]
          exact norm_le_zero_iff.1 (z0 _ fun k =>
            Set.mem_iInter₂.1 (Set.mem_iInter.1 hz ({v}, k)).2.2 v (by simp)))
      rwa [this]
  refine ⟨p.1, 1 / (p.2 + 1 : ℝ), by positivity, fun z h1 h2 h3 => hp ⟨?_, h3, Set.mem_iInter₂.2 h2⟩⟩
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le (by simp [adeleFinitePart]; positivity) ((pi_norm_le_iff_of_nonneg (by positivity)).2 h1)
theorem approx_fin {N : Set (AA F S0)} (hN : N ∈ 𝓝 0) (x : AA F S0) :
    ∃ q : F, adeleFinitePart (x - toAdeles S0 q) ∈ N := by
  classical
  obtain ⟨T, ε, hε, h⟩ := nhds_fin hN
  let x' : (v : Pl F) → Fv F v := fun v => if hv : v ∈ S0 then x.1.2 ⟨v, hv⟩ else finiteAdeleEval ⟨v, hv⟩ x.2
  have e1 (v : S0) : x' v.1 = x.1.2 v := dif_pos v.2
  have e2 (v : Pf F S0) : x' v.1 = finiteAdeleEval v x.2 := dif_neg v.2
  have hx : ∀ᶠ v in cofinite, ‖x' v‖ ≤ 1 := by
    refine (S0.finite_toSet.union ((eventually_norm_finiteAdeleEval_le_one x.2).image Subtype.val)).subset fun v hv => ?_
    by_cases h0 : v ∈ S0
    · exact Or.inl h0
    · exact Or.inr ⟨⟨v, h0⟩, by simpa [← e2] using hv, rfl⟩
  obtain ⟨q, h1, h2⟩ := strong_approx x' hx (S0 ∪ T.image Subtype.val) (lt_min hε one_pos)
  have e3 (v : Pf F S0) : finiteAdeleEval v (x - toAdeles S0 q).2 = x' v.1 - toV v.1 q := by
    rw [e2, Prod.snd_sub, map_sub]; rfl
  refine ⟨q, h _ (fun v => ?_) (fun v hv => ?_) fun v => ?_⟩
  · have := (h1 v.1 (Finset.mem_union_left _ v.2)).trans (min_le_left _ _)
    rw [e1] at this; exact this
  · rw [e3]
    exact (h1 v.1 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))).trans (min_le_left _ _)
  · rw [e3]
    by_cases hv : v.1 ∈ S0 ∪ T.image Subtype.val
    · exact (h1 _ hv).trans (min_le_right _ _)
    · exact h2 _ hv
theorem approx_cpt {N K : Set (AA F S0)} (hN : N ∈ 𝓝 0) (hK : IsCompact K) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ x ∈ K, ∃ q : F, adeleFinitePart (x - toAdeles S0 q) ∈ N ∧ ‖(x - toAdeles S0 q).1.1‖ ≤ B := by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun q : F => {x | adeleFinitePart (x - toAdeles S0 q) ∈ interior N})
    (fun q => isOpen_interior.preimage (continuous_adeleFinitePart.comp (continuous_id.sub continuous_const)))
    fun x _ => Set.mem_iUnion.2 (approx_fin (interior_mem_nhds.2 hN) x)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fun x => x.1.1) (by fun_prop)
  refine ⟨max B 0 + ∑ q ∈ t, ‖(toAdeles S0 q).1.1‖, by positivity, fun x hx => ?_⟩
  obtain ⟨q, hq, h⟩ := Set.mem_iUnion₂.1 (ht hx)
  refine ⟨q, interior_subset h, (norm_sub_le x.1.1 (toAdeles S0 q).1.1).trans (add_le_add
    ((hB x hx).trans (le_max_left _ _)) ?_)⟩
  exact Finset.single_le_sum (f := fun q => ‖(toAdeles S0 q).1.1‖) (fun _ _ => norm_nonneg _) hq
end SymplecticTransfer.IteratedFiniteDifferences
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.IteratedFiniteDifferences
open AdelicSymplecticBasics
variable {n : ℕ} (β : Blocks n) (c : Fin n)
section alg
variable {A B : Type} [CommRing A] [CommRing B]
def Reg (a b : Fin n) : Prop := β.blk a = β.blk b ∧ a ≤ c ∧ c < b
instance (a b : Fin n) : Decidable (Reg β c a b) := by unfold Reg; infer_instance
def blockMask₂ (X : Matrix (Fin n) (Fin n) A) : Matrix (Fin n) (Fin n) A :=
  of fun a b => if Reg β c a b then X a b else 0
variable {β c}
theorem blockMask_apply (X : Matrix (Fin n) (Fin n) A) (a b) :
    blockMask₂ β c X a b = if Reg β c a b then X a b else 0 := rfl
theorem blockMask_mul_blockMask (X Y : Matrix (Fin n) (Fin n) A) : blockMask₂ β c X * blockMask₂ β c Y = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [blockMask_apply, blockMask_apply]
  split_ifs with h h'
  · exact absurd h.2.2 (not_lt.2 h'.2.1)
  all_goals simp
theorem blockMask_add (X Y : Matrix (Fin n) (Fin n) A) : blockMask₂ β c (X + Y) = blockMask₂ β c X + blockMask₂ β c Y := by
  ext a b; simp only [blockMask_apply, Matrix.add_apply]; split_ifs <;> simp
theorem blockMask_zero : blockMask₂ β c (0 : Matrix (Fin n) (Fin n) A) = 0 := by ext a b; simp [blockMask_apply]
theorem blockMask_map (f : A →+* B) (X : Matrix (Fin n) (Fin n) A) :
    (blockMask₂ β c X).map f = blockMask₂ β c (X.map f) := by
  ext a b; simp only [blockMask_apply, Matrix.map_apply]; split_ifs <;> simp
variable (β c) in
def uX (X : Matrix (Fin n) (Fin n) A) : GL (Fin n) A :=
  ⟨1 + blockMask₂ β c X, 1 - blockMask₂ β c X, by simp [mul_sub, add_mul, blockMask_mul_blockMask], by simp [sub_mul, mul_add, blockMask_mul_blockMask]⟩
theorem val_blockUnipotent (X : Matrix (Fin n) (Fin n) A) : (uX β c X).val = 1 + blockMask₂ β c X := rfl
theorem uX_inv_val_eq_one_sub (X : Matrix (Fin n) (Fin n) A) : ((uX β c X)⁻¹).val = 1 - blockMask₂ β c X := rfl
theorem blockUnipotent_add₄ (X Y : Matrix (Fin n) (Fin n) A) : uX β c (X + Y) = uX β c X * uX β c Y :=
  Units.ext (by simp [val_blockUnipotent, blockMask_add, mul_add, add_mul, blockMask_mul_blockMask, add_assoc])
theorem blockUnipotent_zero₅ : uX β c (0 : Matrix (Fin n) (Fin n) A) = 1 := Units.ext (by simp [val_blockUnipotent, blockMask_zero])
theorem map_blockUnipotent (f : A →+* B) (X : Matrix (Fin n) (Fin n) A) :
    GeneralLinearGroup.map f (uX β c X) = uX β c (X.map f) := Units.ext (by
  rw [val_blockUnipotent, ← blockMask_map]
  show (1 + blockMask₂ β c X).map f = _
  rw [Matrix.map_add _ (map_add f), Matrix.map_one _ (map_zero f) (map_one f)])
theorem continuous_blockUnipotent₃ [TopologicalSpace A] [IsTopologicalRing A] :
    Continuous (uX β c : Matrix (Fin n) (Fin n) A → _) := by
  have h (a b) : Continuous fun X : Matrix (Fin n) (Fin n) A => blockMask₂ β c X a b := by
    simp only [blockMask_apply]; split_ifs
    exacts [continuous_id.matrix_elem a b, continuous_const]
  exact cont_gl (fun a b => continuous_const.add (h a b)) fun a b => continuous_const.sub (h a b)
theorem exists_inQ_uX (X : Matrix (Fin n) (Fin n) A) : ∃ l, β.HasLeviComponent l (uX β c X) :=
  Blocks.exists_hasLeviComponent fun a b h => by
    have : a ≠ b := by rintro rfl; simp at h
    rw [val_blockUnipotent, Matrix.add_apply, blockMask_apply, if_neg fun h' => h.ne' h'.1, Matrix.one_apply_ne this, add_zero]
def IsBlockDiagonalUpperTriangular (β : Blocks n) (m : Matrix (Fin n) (Fin n) A) : Prop :=
  ∀ a b, m a b ≠ 0 → a ≤ b ∧ β.blk a = β.blk b
theorem IsBlockDiagonalUpperTriangular.conj {m m' : Matrix (Fin n) (Fin n) A} (h : IsBlockDiagonalUpperTriangular β m) (h' : IsBlockDiagonalUpperTriangular β m') (X : Matrix (Fin n) (Fin n) A) {a b : Fin n}
    (hab : ¬ Reg β c a b) : (m * blockMask₂ β c X * m') a b = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun e _ => ?_
  by_cases h1 : m a e = 0; · simp [h1]
  by_cases h2 : m' f b = 0; · simp [h2]
  rw [blockMask_apply, if_neg, mul_zero, zero_mul]
  rintro ⟨r1, r2, r3⟩
  exact hab ⟨(h a e h1).2.trans (r1.trans (h' f b h2).2), (h a e h1).1.trans r2, r3.trans_le (h' f b h2).1⟩
def cut (β : Blocks n) (c c' : Fin n) (h : c < c') (h' : β.blk c = β.blk c') : Blocks n where
  r := β.r + 1
  blk a := if a ≤ c then (β.blk a).castSucc else (β.blk a).succ
  mono a b hab := by
    have := β.mono hab
    rw [Fin.le_def] at this hab ⊢
    dsimp only
    split_ifs with h1 h2 <;> simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
  surj i := by
    rcases lt_trichotomy (i : ℕ) (β.blk c) with hi | hi | hi
    · obtain ⟨a, ha⟩ := β.surj ⟨i, hi.trans (β.blk c).2⟩
      have : a ≤ c := le_of_not_gt fun hh => by
        have := β.mono hh.le; rw [ha, Fin.le_def] at this; simp at this; omega
      exact ⟨a, by simp [this, ha]⟩
    · exact ⟨c, Fin.ext (by simp [hi])⟩
    · by_cases h2 : (i : ℕ) = β.blk c + 1
      · exact ⟨c', Fin.ext (by simp [not_le.2 h, h2, h'])⟩
      · obtain ⟨a, ha⟩ := β.surj ⟨i - 1, by have := i.2; omega⟩
        have : ¬ a ≤ c := fun hh => by
          have := β.mono hh; rw [ha, Fin.le_def] at this; simp at this; omega
        exact ⟨a, Fin.ext (by simp [this, ha]; omega)⟩
theorem cut_val {c' h h'} (a : Fin n) :
    ((cut β c c' h h').blk a : ℕ) = if a ≤ c then (β.blk a : ℕ) else β.blk a + 1 := by
  simp only [cut]; split_ifs <;> simp
theorem cut_finer {c' h h'} : (cut β c c' h h').Finer β := by
  refine ⟨Nat.lt_succ_self _, fun a b e => Fin.ext ?_⟩
  have e' := congrArg Fin.val e
  rw [cut_val, cut_val] at e'
  split_ifs at e' with h1 h2 h2
  · exact e'
  · have := β.mono (h1.trans (not_le.1 h2).le); rw [Fin.le_def] at this; omega
  · have := β.mono (h2.trans (not_le.1 h1).le); rw [Fin.le_def] at this; omega
  · omega
theorem cut_split {c' h h'} {u : GL (Fin n) A} (hu : Rad (cut β c c' h h').wt u.val) :
    Rad β.wt (u * (uX β c u.val)⁻¹).val := by
  intro a b hab
  have hab' : (β.blk b : ℕ) ≤ β.blk a := by simp only [Blocks.wt] at hab; omega
  have H (e : Fin n) (he : ((cut β c c' h h').blk e : ℕ) ≤ (cut β c c' h h').blk a) :
      u.val a e = (1 : Matrix _ _ A) a e := hu a e (by simp only [Blocks.wt]; omega)
  have e1 : (u.val * blockMask₂ β c u.val) a b = ((1 : Matrix (Fin n) (Fin n) A) * blockMask₂ β c u.val) a b := by
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hr : Reg β c e b
    · rw [H e]
      rw [cut_val, cut_val, if_pos hr.2.1, hr.1]; split_ifs <;> omega
    · simp [blockMask_apply, hr]
  rw [Units.val_mul, uX_inv_val_eq_one_sub, mul_sub, mul_one, Matrix.sub_apply, e1, one_mul, blockMask_apply]
  split_ifs with hr
  · rw [sub_self, Matrix.one_apply_ne (hr.2.1.trans_lt hr.2.2).ne]
  · rw [sub_zero, H]
    rw [cut_val, cut_val]
    split_ifs with h1 h2 h2 <;> try omega
    have : (β.blk a : ℕ) ≠ β.blk b := fun e => hr ⟨Fin.ext e, h2, not_le.1 h1⟩
    omega
end alg
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
abbrev InfinitePlaceRealMatrices (F : Type) [Field F] (n : ℕ) := InfinitePlace F → Fin n → Fin n → ℝ
def uA (X : Matrix (Fin n) (Fin n) (AA F S0)) : AdelicGL F S0 (Fin n) :=
  (uX β c (X.map (RingHom.fst _ _)), uX β c (X.map (RingHom.snd _ _)))
def inR (S0 : Finset (Pl F)) (Z : InfinitePlaceRealMatrices F n) : Matrix (Fin n) (Fin n) (RR F S0) :=
  of fun a b => (fun w => Z w a b, 0)
def uI (S0 : Finset (Pl F)) (Z : InfinitePlaceRealMatrices F n) : GL (Fin n) (RR F S0) := uX β c (inR S0 Z)
abbrev πI : GL (Fin n) (RR F S0) →* GL (Fin n) (InfinitePlace F → ℝ) :=
  GeneralLinearGroup.map (RingHom.fst _ _)
abbrev πS : GL (Fin n) (RR F S0) →* GL (Fin n) ((v : S0) → Fv F v.1) :=
  GeneralLinearGroup.map (RingHom.snd _ _)
variable {β c}
theorem π_ext {a b : GL (Fin n) (RR F S0)} (h : πI a = πI b) (h' : πS a = πS b) : a = b :=
  Units.ext (Matrix.ext fun i j => Prod.ext (congrArg (fun g : GL (Fin n) _ => g.val i j) h)
    (congrArg (fun g : GL (Fin n) _ => g.val i j) h'))
theorem adelicBlockUnipotent_add (X Y : Matrix (Fin n) (Fin n) (AA F S0)) : uA β c (X + Y) = uA β c X * uA β c Y :=
  Prod.ext (by simp only [uA, Prod.fst_mul, ← blockUnipotent_add₄]; rfl) (by simp only [uA, Prod.snd_mul, ← blockUnipotent_add₄]; rfl)
theorem adelicBlockUnipotent_zero : uA β c (0 : Matrix (Fin n) (Fin n) (AA F S0)) = 1 := Prod.ext blockUnipotent_zero₅ blockUnipotent_zero₅
theorem continuous_adelicBlockUnipotent : Continuous (uA β c : Matrix (Fin n) (Fin n) (AA F S0) → _) :=
  (continuous_blockUnipotent₃.comp (continuous_id.matrix_map continuous_fst)).prodMk
    (continuous_blockUnipotent₃.comp (continuous_id.matrix_map continuous_snd))
theorem adelicBlockUnipotent_map_toAdeles (q : Matrix (Fin n) (Fin n) F) : uA β c (q.map (toAdeles S0)) = rationalToAdelicGL₃ (uX β c q) :=
  Prod.ext (map_blockUnipotent (toSemilocalRing F S0) q).symm (map_blockUnipotent (toFiniteAdelesAway F S0) q).symm
theorem uI_map_add (Z Z' : InfinitePlaceRealMatrices F n) : uI β c S0 (Z + Z') = uI β c S0 Z * uI β c S0 Z' := by
  rw [uI, uI, uI, ← blockUnipotent_add₄]; congr 1; ext a b <;> simp [inR]
theorem uI_map_zero : uI β c S0 (0 : InfinitePlaceRealMatrices F n) = 1 := blockUnipotent_zero₅
theorem piS_uI_eq_one (Z : InfinitePlaceRealMatrices F n) : πS (uI β c S0 Z) = 1 := (map_blockUnipotent _ _).trans blockUnipotent_zero₅
theorem continuous_archimedeanBlockUnipotent : Continuous (uI β c S0 : InfinitePlaceRealMatrices F n → _) :=
  continuous_blockUnipotent₃.comp (continuous_matrix fun a b => by simp only [inR, of_apply]; fun_prop)
def SameFin (g m : AdelicGL F S0 (Fin n)) : Prop := πS g.1 = πS m.1 ∧ g.2 = m.2
theorem SameFin.conj {g m j : AdelicGL F S0 (Fin n)} (h : SameFin g m) (hj : πI j.1 = 1) :
    g⁻¹ * j * g = m⁻¹ * j * m :=
  Prod.ext (π_ext (by simp [hj]) (by simp [h.1])) (by simp [h.2])
theorem reduce {G : AdelicGL F S0 (Fin n) → ℂ} (hV : ∀ u ∈ β.V F S0, ∀ g, G (u * g) = G g)
    (hQ : ∀ γ l g, β.HasLeviComponent l γ → G (rationalToAdelicGL₃ γ * g) = G g)
    (hW : ∀ᶠ w in 𝓝 (1 : AdelicGL F S0 (Fin n)), πI w.1 = 1 → ∀ g, G (g * w) = G g)
    {c' h h'} {K M : Set (AdelicGL F S0 (Fin n))} (hK : IsCompact K) (hM : IsCompact M)
    (hKV : ∀ u ∈ K, u ∈ (cut β c c' h h').V F S0) : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ K, ∃ x : InfinitePlaceRealMatrices F n, ‖x‖ ≤ B ∧
      ∀ g, (∃ m ∈ M, SameFin g m) → G (u * g) = G ((uI β c S0 x, 1) * g) := by
  let mat : (Fin n × Fin n → AA F S0) → Matrix (Fin n) (Fin n) (AA F S0) := fun X => of fun a b => X (a, b)
  have hmat : Continuous mat := continuous_matrix fun a b => continuous_apply (a, b)
  have h1 := hM.eventually_forall_of_forall_eventually (x₀ := (0 : Fin n × Fin n → AA F S0))
    (P := fun X m => πI (m⁻¹ * uA β c (mat X) * m).1 = 1 → ∀ g, G (g * (m⁻¹ * uA β c (mat X) * m)) = G g)
    fun m _ => by
      have hc : Continuous fun z : (Fin n × Fin n → AA F S0) × AdelicGL F S0 (Fin n) =>
          z.2⁻¹ * uA β c (mat z.1) * z.2 :=
        (continuous_snd.inv.mul (continuous_adelicBlockUnipotent.comp (hmat.comp continuous_fst))).mul continuous_snd
      have := hc.tendsto (0, m)
      rw [show mat (0, m).1 = 0 from rfl, adelicBlockUnipotent_zero, mul_one, inv_mul_cancel] at this
      exact this.eventually hW
  rw [nhds_pi] at h1
  obtain ⟨I, N, hN, hI⟩ := Filter.mem_pi'.1 h1
  let ent : AdelicGL F S0 (Fin n) → Fin n × Fin n → AA F S0 := fun u p => (u.1.val p.1 p.2, u.2.val p.1 p.2)
  choose B hB0 hB using fun p : Fin n × Fin n => approx_cpt (hN p) (hK.image (f := fun u => ent u p)
    (((gl_entry_cont _ _).comp continuous_fst).prodMk ((gl_entry_cont _ _).comp continuous_snd)))
  have hs : 0 ≤ ∑ p, B p := Finset.sum_nonneg fun p _ => hB0 p
  refine ⟨∑ p, B p, hs, fun u hu => ?_⟩
  choose q hq1 hq2 using fun p => hB p _ ⟨u, hu, rfl⟩
  refine ⟨fun w a b => (ent u (a, b) - toAdeles S0 (q (a, b))).1.1 w, ?_, ?_⟩
  · refine (pi_norm_le_iff_of_nonneg hs).2 fun w => (pi_norm_le_iff_of_nonneg hs).2 fun a =>
      (pi_norm_le_iff_of_nonneg hs).2 fun b => ((norm_le_pi_norm _ w).trans (hq2 (a, b))).trans ?_
    exact Finset.single_le_sum (fun p _ => hB0 p) (Finset.mem_univ _)
  rintro g ⟨m, hm, hg⟩
  set x : InfinitePlaceRealMatrices F n := fun w a b => (ent u (a, b) - toAdeles S0 (q (a, b))).1.1 w
  let Xf := mat fun p => adeleFinitePart (ent u p - toAdeles S0 (q p))
  have hf : πI (uA β c Xf).1 = 1 := (map_blockUnipotent _ _).trans blockUnipotent_zero₅
  have e1 : mat (ent u) = (of fun a b => q (a, b)).map (toAdeles S0) +
      (of fun a b => adeleOfInfinitePart fun w => x w a b) + Xf := by
    refine Matrix.ext fun a b => ?_
    have := inf_add_fin (ent u (a, b) - toAdeles S0 (q (a, b)))
    rw [eq_sub_iff_add_eq'] at this
    exact this.symm.trans (add_assoc _ _ _).symm
  have e2 : uA β c (of fun a b => adeleOfInfinitePart fun w => x w a b) = (uI β c S0 x, 1) := Prod.ext rfl blockUnipotent_zero₅
  have hv : u * (uA β c (mat (ent u)))⁻¹ ∈ β.V F S0 :=
    mem_adelicRadicalGL_iff.2 ⟨cut_split (mem_adelicRadicalGL_iff.1 (hKV u hu)).1, cut_split (mem_adelicRadicalGL_iff.1 (hKV u hu)).2⟩
  obtain ⟨l, hl⟩ := exists_inQ_uX (β := β) (c := c) (of fun a b => q (a, b))
  have e3 := hI (fun p _ => hq1 p) m hm (by simp [hf, Xf]) ((uI β c S0 x, 1) * g)
  rw [← hg.conj hf] at e3
  have e4 : uA β c (mat (ent u)) = rationalToAdelicGL₃ (uX β c (of fun a b => q (a, b))) * (uI β c S0 x, 1) *
      uA β c Xf := by rw [e1, adelicBlockUnipotent_add, adelicBlockUnipotent_add, adelicBlockUnipotent_map_toAdeles, e2]
  calc G (u * g) = G (u * (uA β c (mat (ent u)))⁻¹ * (uA β c (mat (ent u)) * g)) := by congr 1; group
    _ = G (rationalToAdelicGL₃ (uX β c (of fun a b => q (a, b))) * ((uI β c S0 x, 1) * g * (g⁻¹ * uA β c Xf * g))) := by
      rw [hV _ hv, e4]; congr 1; group
    _ = _ := by rw [hQ _ l _ hl]; exact e3
end SymplecticTransfer.IteratedFiniteDifferences
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.IteratedFiniteDifferences
open AdelicSymplecticBasics
variable {n : ℕ} {β : Blocks n} {c : Fin n}
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
variable {μ : Measure (GL (Fin n) (RR F S0))} [μ.IsHaarMeasure] {Φ : AdelicGL F S0 (Fin n) → ℂ}
  {η : GL (Fin n) (RR F S0) → ℂ}
theorem conv_shift (g : AdelicGL F S0 (Fin n)) (j : GL (Fin n) (RR F S0)) :
    conv μ Φ η (g * (j, 1)) = ∫ h, Φ (g * (h, 1)) * η (j⁻¹ * h) ∂μ := by
  rw [← integral_mul_left_eq_self _ j, conv]
  simp [mul_assoc]
theorem conv_cont (hΦ : Continuous Φ) (hη : Continuous η) (hs : HasCompactSupport η) :
    Continuous (conv μ Φ η) := by
  have : SecondCountableTopology (AdelicGL F S0 (Fin n)) := inferInstance
  have : FirstCountableTopology (AdelicGL F S0 (Fin n)) :=
    TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
  have := continuous_parametric_integral_of_continuous (μ := μ)
    (f := fun (a : AdelicGL F S0 (Fin n)) (h : GL (Fin n) (RR F S0)) => Φ (a * (h, 1)) * η h)
    (show Continuous fun z : AdelicGL F S0 (Fin n) × GL (Fin n) (RR F S0) => Φ (z.1 * (z.2, 1)) * η z.2 from
      (hΦ.comp (continuous_fst.mul (continuous_snd.prodMk continuous_const))).mul
      (hη.comp continuous_snd)) hs
  convert this using 2 with a
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun h hh => by
    rw [image_eq_zero_of_notMem_tsupport hh, mul_zero]).symm
theorem conv_fin (hΦ : FinSmooth Φ) (hη : Test η) :
    ∀ᶠ w in 𝓝 (1 : AdelicGL F S0 (Fin n)), πI w.1 = 1 → ∀ g, conv μ Φ η (g * w) = conv μ Φ η g := by
  obtain ⟨-, -, -, J, hJ, hJ'⟩ := hη
  have h1 := (continuous_fst.tendsto (1 : AdelicGL F S0 (Fin n))).eventually (eventually_nhdsWithin_iff.1 hJ')
  have h2 := (continuous_snd.tendsto (1 : AdelicGL F S0 (Fin n))).eventually
    (hΦ.mem_nhds (show rt (1, 1) Φ = Φ from rightTranslate_one₃ Φ))
  filter_upwards [h1, h2] with w hw1 hw2 hw g
  have hj : w.1 ∈ J := hw1 (congrArg Units.val hw)
  have e : g * w = g * (1, w.2) * (w.1, 1) := by rw [mul_assoc]; simp
  rw [e, conv_shift, conv]
  congr 1; funext h
  rw [hJ _ (inv_mem hj), ← congrFun hw2 (g * (h, 1))]
  simp [mul_assoc]
theorem conv_base (hη : Continuous η) (hs : HasCompactSupport η) {g : AdelicGL F S0 (Fin n)} {M : ℝ}
    (hM : ∀ h ∈ tsupport η, ‖Φ (g * (h, 1))‖ ≤ M) : ‖conv μ Φ η g‖ ≤ M * ∫ h, ‖η h‖ ∂μ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hη.integrable_of_hasCompactSupport hs).norm.const_mul M)
    (.of_forall fun h => ?_)
  rw [norm_mul]
  by_cases hh : h ∈ tsupport η
  · exact mul_le_mul_of_nonneg_right (hM h hh) (norm_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hh]
theorem exists_mix (a b : GL (Fin n) (RR F S0)) : ∃ g : GL (Fin n) (RR F S0),
    (∀ i j, (g.val i j).1 = (a.val i j).1) ∧ ∀ i j, (g.val i j).2 = (b.val i j).2 := by
  let mx (x y : Matrix (Fin n) (Fin n) (RR F S0)) : Matrix (Fin n) (Fin n) (RR F S0) :=
    of fun i j => ((x i j).1, (y i j).2)
  have h (x y x' y') (e : x * x' = 1) (e' : y * y' = 1) : mx x y * mx x' y' = 1 := by
    refine Matrix.ext fun i j => Prod.ext ?_ ?_
    · rw [← e]; simp [mx, Matrix.mul_apply, Prod.fst_sum]
    · rw [← e']; simp [mx, Matrix.mul_apply, Prod.snd_sum]
  exact ⟨⟨mx a.val b.val, mx (a⁻¹).val (b⁻¹).val, h _ _ _ _ a.mul_inv b.mul_inv,
    h _ _ _ _ a.inv_mul b.inv_mul⟩, fun _ _ => rfl, fun _ _ => rfl⟩
theorem ball_compact (R : ℝ) : IsCompact {x : GL (Fin n) (RR F S0) |
    (∀ a b, ‖x.val a b‖ ≤ R) ∧ ∀ a b, ‖(x⁻¹).val a b‖ ≤ R} := by
  have h : IsCompact (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n =>
      Metric.closedBall (0 : RR F S0) R) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  convert (gl_closedEmb (ι := Fin n) (A := RR F S0)).isCompact_preimage (h.prod h) using 1
  ext x
  exact ⟨fun hx => ⟨fun a _ b _ => mem_closedBall_zero_iff.2 (hx.1 a b),
    fun a _ b _ => mem_closedBall_zero_iff.2 (hx.2 a b)⟩,
    fun hx => ⟨fun a b => mem_closedBall_zero_iff.1 (hx.1 a trivial b trivial),
      fun a b => mem_closedBall_zero_iff.1 (hx.2 a trivial b trivial)⟩⟩
variable (β c) in
def cj (g : GL (Fin n) (RR F S0)) (Z : InfinitePlaceRealMatrices F n) : Matrix (Fin n) (Fin n) (RR F S0) :=
  (g⁻¹).val * blockMask₂ β c (inR S0 Z) * g.val
theorem conjBlockNilpotent_add (g : GL (Fin n) (RR F S0)) (Z Z' : InfinitePlaceRealMatrices F n) :
    cj β c g (Z + Z') = cj β c g Z + cj β c g Z' := by
  have : inR S0 (Z + Z') = inR S0 Z + inR S0 Z' := by ext a b <;> simp [inR]
  rw [cj, this, blockMask_add, mul_add, add_mul]; rfl
theorem val_conj_archimedeanBlockUnipotent (g : GL (Fin n) (RR F S0)) (Z : InfinitePlaceRealMatrices F n) :
    (g⁻¹ * uI β c S0 Z * g).val = 1 + cj β c g Z ∧ ((g⁻¹ * uI β c S0 Z * g)⁻¹).val = 1 - cj β c g Z := by
  constructor
  · rw [Units.val_mul, Units.val_mul, uI, val_blockUnipotent, mul_add, add_mul, mul_one, g.inv_mul]; rfl
  · rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← mul_assoc, Units.val_mul, Units.val_mul, uI,
      uX_inv_val_eq_one_sub, mul_sub, sub_mul, mul_one, g.inv_mul]; rfl
theorem one_ent (a b : Fin n) : ‖(1 : Matrix (Fin n) (Fin n) (RR F S0)) a b‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs
  · exact max_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp)
      ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp)
  · simp
theorem conv_diff (hΦ : Continuous Φ) (hη : Test η) {B C0 : ℝ} (hB : 0 ≤ B) (hC0 : 0 ≤ C0) (j : ℕ) :
    ∃ K, IsCompact K ∧ ∃ C, 0 ≤ C ∧ ∀ (g : AdelicGL F S0 (Fin n)) (ε M : ℝ), 0 ≤ ε → ε ≤ C0 → 0 ≤ M →
      (∀ Z, matrixEntrySupNorm (cj β c g.1 Z) ≤ ε * ‖Z‖) → (∀ h ∈ K, ‖Φ (g * (h, 1))‖ ≤ M) →
      ∀ l : List (InfinitePlaceRealMatrices F n), l.length = j → (∀ Y ∈ l, ‖Y‖ ≤ B) →
        ‖DD l (fun Z => conv μ Φ η ((uI β c S0 Z, 1) * g)) 0‖ ≤ C * M * ε ^ j := by
  obtain ⟨hc, hs, ⟨η₁, η₂, hη₁, hη⟩, -⟩ := hη
  let cI : Matrix (Fin n) (Fin n) (RR F S0) → InfinitePlaceRealMatrices F n := fun m w a b => (m a b).1 w
  have cIn (m) : ‖cI m‖ ≤ matrixEntrySupNorm m := (pi_norm_le_iff_of_nonneg (mnorm_nonneg' m)).2 fun w =>
    (pi_norm_le_iff_of_nonneg (mnorm_nonneg' m)).2 fun a => (pi_norm_le_iff_of_nonneg (mnorm_nonneg' m)).2 fun b =>
      ((norm_le_pi_norm _ w).trans (norm_fst_le _)).trans (le_mnorm m a b)
  obtain ⟨η₃, C3, hC3, h3, hη'⟩ : ∃ (η₃ : GL (Fin n) (RR F S0) → ℂ) (C3 : ℝ), 0 ≤ C3 ∧ (∀ h, ‖η₃ h‖ ≤ C3) ∧
      ∀ x h, πS x = 1 → η (x * h) = η₁ (cI (x * h).val) * η₃ h := by
    by_cases h0 : ∃ h0, η h0 ≠ 0
    · obtain ⟨h0, h0'⟩ := h0
      obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
      have h1 : η₁ (cI h0.val) ≠ 0 := fun e => h0' (by rw [hη]; exact mul_eq_zero_of_left e _)
      refine ⟨fun h => η₂ fun v a b => (h.val a b).2 v, C / ‖η₁ (cI h0.val)‖,
        div_nonneg ((norm_nonneg _).trans (hC 1)) (norm_nonneg _), fun h => ?_, fun x h hx => ?_⟩
      · obtain ⟨g, g1, g2⟩ := exists_mix h0 h
        have := hC g
        rw [hη, norm_mul] at this
        simp only [g1, g2] at this
        rw [le_div_iff₀ (norm_pos_iff.2 h1), mul_comm]; exact this
      · have e : πS (x * h) = πS h := by rw [map_mul, hx, one_mul]
        rw [hη]; congr 2; funext v a b
        exact congrArg (fun g : GL (Fin n) ((v : S0) → Fv F v.1) => g.val a b v) e
    · exact ⟨0, 0, le_rfl, by simp, fun x h _ => by simpa using not_not.1 (not_exists.1 h0 (x * h))⟩
  obtain ⟨K, hK, hKd⟩ : ∃ K, IsCompact K ∧ ∀ x : GL (Fin n) (RR F S0), (∀ a b, ‖x.val a b‖ ≤ 1 + C0 * (j * B)) →
      (∀ a b, ‖(x⁻¹).val a b‖ ≤ 1 + C0 * (j * B)) → ∀ h, x⁻¹ * h ∈ tsupport η → h ∈ K :=
    ⟨_, (ball_compact (1 + C0 * (j * B))).mul hs, fun x h1 h2 h h3 =>
      ⟨x, ⟨h1, h2⟩, _, h3, mul_inv_cancel_left _ _⟩⟩
  obtain ⟨R, hR⟩ := hK.bddAbove_image (f := fun h => hl h) (continuous_glHeight (R := RR F S0)).continuousOn
  set R' := max R 0
  have hR0 : 0 ≤ R' := le_max_right _ _
  obtain ⟨C, hC, hD⟩ := norm_iteratedDifference_le j ℂ η₁ hη₁ (R' + n * (B * R') * C0)
  refine ⟨K, hK, C * (n * (B * R')) ^ j * C3 * μ.real K, by positivity, ?_⟩
  intro g ε M h0 hε hM hcj hΦM l hl hlB
  have e1 : (fun Z => conv μ Φ η ((uI β c S0 Z, 1) * g)) =
      fun Z => ∫ h, Φ (g * (h, 1)) * η ((g.1⁻¹ * uI β c S0 Z * g.1)⁻¹ * h) ∂μ := by
    funext Z
    rw [← conv_shift]; congr 1
    exact Prod.ext (by simp [mul_assoc]) (by simp)
  have hint (Z : InfinitePlaceRealMatrices F n) : Integrable
      (fun h => Φ (g * (h, 1)) * η ((g.1⁻¹ * uI β c S0 Z * g.1)⁻¹ * h)) μ :=
    ((hΦ.comp (continuous_const.mul (continuous_id.prodMk continuous_const))).mul
      (hc.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
      (hs.comp_homeomorph (Homeomorph.mulLeft _)).mul_left
  rw [e1, (iteratedDifference_integral₂ hint l 0).2, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun h hh => ?_]
  · refine (norm_setIntegral_le_of_norm_le_const (C := M * (C * (n * (B * R') * ε) ^ j * C3))
      hK.measure_lt_top fun h hh => ?_).trans_eq (by ring)
    let L : InfinitePlaceRealMatrices F n →+ InfinitePlaceRealMatrices F n := AddMonoidHom.mk' (fun Z => -cI (cj β c g.1 Z * h.val)) fun Z Z' => by
      rw [conjBlockNilpotent_add, add_mul, ← neg_add]; rfl
    have e2 : (fun Z => Φ (g * (h, 1)) * η ((g.1⁻¹ * uI β c S0 Z * g.1)⁻¹ * h)) = fun Z =>
        ((AddMonoidHom.mulLeft (Φ (g * (h, 1)))).comp (AddMonoidHom.mulRight (η₃ h)))
          (η₁ (cI h.val + L Z)) := by
      funext Z
      rw [hη' _ _ (by simp [piS_uI_eq_one]), Units.val_mul, (val_conj_archimedeanBlockUnipotent _ _).2, sub_mul, one_mul]
      rw [show cI h.val + L Z = cI (h.val - cj β c g.1 Z * h.val) from (sub_eq_add_neg _ _).symm]
      rfl
    have hh' : matrixEntrySupNorm h.val ≤ R' := ((le_max_left _ _).trans (hR ⟨h, hh, rfl⟩)).trans (le_max_left _ _)
    have h5 : 0 ≤ n * (B * R') := by positivity
    have := hD (n * (B * R') * ε) (l.map L) (cI h.val + L 0) (by positivity)
      ((mul_le_mul_of_nonneg_left hε h5).trans (le_add_of_nonneg_left hR0)) (by simpa using hl)
      (fun Y hY => by
        obtain ⟨Z, hZ, rfl⟩ := List.mem_map.1 hY
        refine (norm_neg _).le.trans ((cIn _).trans ((mnorm_mul_le _ _).trans ?_))
        rw [Fintype.card_fin, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact (mul_le_mul ((hcj Z).trans (mul_le_mul_of_nonneg_left (hlB Z hZ) h0)) hh' (mnorm_nonneg' _)
          (by positivity)).trans_eq (by ring))
      (by rw [map_zero, add_zero]; exact ((cIn _).trans hh').trans (le_add_of_nonneg_right (by positivity)))
    rw [e2, iteratedDifference_comp₂]
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, AddMonoidHom.coe_mulRight, norm_mul]
    exact mul_le_mul (hΦM h hh) (mul_le_mul this (h3 h) (norm_nonneg _) (by positivity))
      (by positivity) hM
  · refine iteratedDifference_eq_zero_of_ball l hlB 0 (fun Z hZ => ?_) 0 (by simp)
    rw [image_eq_zero_of_notMem_tsupport (f := η) fun hm => hh ?_, mul_zero]
    have hb (a b) : ‖cj β c g.1 Z a b‖ ≤ C0 * (j * B) := (le_mnorm _ a b).trans ((hcj Z).trans
      (mul_le_mul hε (by rwa [zero_add, hl] at hZ) (norm_nonneg _) hC0))
    refine hKd _ (fun a b => ?_) (fun a b => ?_) _ hm
    · rw [(val_conj_archimedeanBlockUnipotent _ _).1]; exact (norm_add_le _ _).trans (add_le_add (one_ent a b) (hb a b))
    · rw [(val_conj_archimedeanBlockUnipotent _ _).2]; exact (norm_sub_le _ _).trans (add_le_add (one_ent a b) (hb a b))
end SymplecticTransfer.IteratedFiniteDifferences
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.IteratedFiniteDifferences
open AdelicSymplecticBasics
variable {n : ℕ} {β : Blocks n} {c : Fin n}
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
variable {μ : Measure (GL (Fin n) (RR F S0))} [μ.IsHaarMeasure] {Φ : AdelicGL F S0 (Fin n) → ℂ}
  {η : GL (Fin n) (RR F S0) → ℂ}
theorem mnorm_le {R : Type} [NormedRing R] {g : Matrix (Fin n) (Fin n) R} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, ‖g i j‖ ≤ c) : matrixEntrySupNorm g ≤ c := (mnorm_le_iff hc).2 h
theorem ht_bdd [Nonempty (Fin n)] {K : Set (AdelicGL F S0 (Fin n))} (hK : IsCompact K) :
    ∃ C, 0 < C ∧ ∀ u ∈ K, adelicHeightGL u ≤ C :=
  let ⟨C, h⟩ := adelicHeightGL_bounded_of_isCompact hK; ⟨max C 1, by positivity, fun u hu => le_max_of_le_left (h u hu)⟩
theorem ad_inv {t : Fin n → ℝ} {a : AdelicGL F S0 (Fin n)} (h : IsArchimedeanDiagonal t a) :
    (a.1⁻¹).val = diagonal fun i => ((fun _ => Real.exp (-t i)), 1) :=
  Units.inv_eq_of_mul_eq_one_right (by
    rw [h.2, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
    exact Prod.ext (funext fun w => by simp [← Real.exp_add]) (mul_one _))
theorem ad_S {t : Fin n → ℝ} {a : AdelicGL F S0 (Fin n)} (h : IsArchimedeanDiagonal t a) : πS a.1 = 1 := Units.ext (by
  show a.1.val.map (RingHom.snd _ _) = 1
  rw [h.2, diagonal_map (map_zero _)]; exact diagonal_one)
theorem ad_ht [Nonempty (Fin n)] {t : Fin n → ℝ} {a : AdelicGL F S0 (Fin n)} (h : IsArchimedeanDiagonal t a) {H : ℝ}
    (hH : ∀ i, |t i| ≤ H) : adelicHeightGL a ≤ Real.exp H ^ Fintype.card (InfinitePlace F) := by
  have e1 (v) : GeneralLinearGroup.map (prS v) a.1 = 1 := Units.ext (by
    show a.1.val.map (prS v) = 1
    rw [h.2, diagonal_map (map_zero _)]; exact diagonal_one)
  have e2 (v : Pl F) : hl (1 : GL (Fin n) (Fv F v)) = 1 := glHeight_one
  have e3 (s : Fin n → ℝ) (hs : ∀ i, s i ≤ H) (w) : matrixEntrySupNorm ((diagonal fun i =>
      (((fun _ => Real.exp (s i)), 1) : RR F S0)).map (prW w)) ≤ Real.exp H := by
    rw [diagonal_map (map_zero _)]
    refine mnorm_le (Real.exp_pos _).le fun i j => ?_
    rw [diagonal_apply]; split_ifs
    · exact (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le (Real.exp_le_exp.2 (hs i))
    · simpa using (Real.exp_pos _).le
  rw [adelicHeightGL_eq_prod, h.1]
  simp only [htf, e1, e2, map_one, Finset.prod_const_one, finprod_one, mul_one]
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => glHeight_nonneg _) fun w _ => max_le ?_ ?_
  · have := e3 t (fun i => (abs_le.1 (hH i)).2) w
    rwa [← h.2] at this
  · have := e3 (fun i => -t i) (fun i => neg_le.1 (abs_le.1 (hH i)).1) w
    rwa [← ad_inv h] at this
theorem growth_nn [Nonempty (Fin n)] (h : ModGrowth Φ) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ g, ‖Φ g‖ ≤ C * adelicHeightGL g ^ A := by
  obtain ⟨C, A, h⟩ := h
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h 1))
    (Real.rpow_pos_of_pos (adelicHeightGL_pos _) _)
  rcases le_total 0 A with hA | hA
  · exact ⟨C, A, hC, hA, h⟩
  set N : ℝ := (Fintype.card (Fin n) : ℝ) ^ Fintype.card (InfinitePlace F)
  have hN : 0 < N := by positivity
  have h1 := adelicHeightGL_pos (1 : AdelicGL F S0 (Fin n))
  have h0 : 0 < √(adelicHeightGL (1 : AdelicGL F S0 (Fin n)) / N) := by positivity
  refine ⟨C * √(adelicHeightGL (1 : AdelicGL F S0 (Fin n)) / N) ^ A, 0, by positivity, le_rfl, fun g => (h g).trans ?_⟩
  rw [Real.rpow_zero, mul_one]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h0 ?_ hA) hC
  have := adelicHeightGL_mul_le g g⁻¹
  rw [mul_inv_cancel, adelicHeightGL_inv] at this
  rw [Real.sqrt_le_left (adelicHeightGL_pos g).le, div_le_iff₀' hN, sq]
  exact this
theorem growth [Nonempty (Fin n)] (h : ModGrowth Φ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ ω Ω, IsCompact ω → IsCompact Ω →
    ∃ C, 0 ≤ C ∧ ∀ υ ∈ ω, ∀ k ∈ Ω, ∀ t a H, IsArchimedeanDiagonal t a → (∀ i, |t i| ≤ H) →
      ‖Φ (υ * a * k)‖ ≤ C * Real.exp (A * H) := by
  obtain ⟨C, A, hC, hA, h⟩ := growth_nn h
  set d := Fintype.card (InfinitePlace F)
  refine ⟨d * A, by positivity, fun ω Ω hω hΩ => ?_⟩
  obtain ⟨C1, p1, h1⟩ := ht_bdd hω
  obtain ⟨C2, p2, h2⟩ := ht_bdd hΩ
  set N : ℝ := (Fintype.card (Fin n) : ℝ) ^ d
  have hN : 0 < N := by positivity
  refine ⟨C * (N * N * C1 * C2) ^ A, by positivity, fun υ hυ k hk t a H ha hH => (h _).trans ?_⟩
  have e : adelicHeightGL (υ * a * k) ≤ N * N * C1 * C2 * Real.exp H ^ d := by
    refine (adelicHeightGL_mul_le _ _).trans ?_
    have := (adelicHeightGL_mul_le υ a).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (h1 υ hυ) (ad_ht ha hH) (adelicHeightGL_pos _).le p1.le) hN.le)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul this (h2 k hk) (adelicHeightGL_pos _).le (by positivity))
      hN.le).trans_eq (by ring)
  rw [mul_assoc C]
  refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (adelicHeightGL_pos _).le e hA).trans_eq ?_) hC
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.exp_nat_mul, ← Real.exp_mul]
  congr 2; ring
theorem conj_le {x y P : Matrix (Fin n) (Fin n) (RR F S0)} {B r : ℝ} (hx : matrixEntrySupNorm x ≤ B) (hy : matrixEntrySupNorm y ≤ B)
    (hP : matrixEntrySupNorm P ≤ r) : matrixEntrySupNorm (x * P * y) ≤ n * n * B * B * r := by
  have hB := (mnorm_nonneg' _).trans hx
  have hr := (mnorm_nonneg' _).trans hP
  have h1 := (mnorm_mul_le x P).trans (mul_le_mul_of_nonneg_left (mul_le_mul hx hP (mnorm_nonneg' _) hB)
    (Nat.cast_nonneg _))
  have h2 := (mnorm_mul_le (x * P) y).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul h1 hy (mnorm_nonneg' _) (by positivity)) (Nat.cast_nonneg _))
  rw [Fintype.card_fin] at h2
  exact h2.trans_eq (by ring)
theorem norm_conjBlockNilpotent_le_exp_neg {ω Ω : Set (AdelicGL F S0 (Fin n))} (hω : IsCompact ω) (hΩ : IsCompact Ω)
    (hBT : ∀ υ ∈ ω, IsBlockDiagonalUpperTriangular β υ.1.val ∧ IsBlockDiagonalUpperTriangular β (υ.1⁻¹).val) : ∃ C0, 0 ≤ C0 ∧ ∀ υ ∈ ω, ∀ k ∈ Ω, ∀ t a s,
      IsArchimedeanDiagonal t a → (∀ i j, Reg β c i j → s ≤ t i - t j) → ∀ Z,
        matrixEntrySupNorm (cj β c (υ * a * k).1 Z) ≤ C0 * Real.exp (-s) * ‖Z‖ := by
  obtain ⟨B, hB⟩ := ((hω.union hΩ).image continuous_fst).bddAbove_image (f := fun g => hl g)
    (continuous_glHeight (R := RR F S0)).continuousOn
  have hb (g) (hg : g ∈ ω ∪ Ω) : matrixEntrySupNorm g.1.val ≤ B ∧ matrixEntrySupNorm (g.1⁻¹).val ≤ B :=
    max_le_iff.1 (hB ⟨g.1, ⟨g, hg, rfl⟩, rfl⟩)
  refine ⟨n * n * B * B * (n * n * B * B), by
    have := mul_self_nonneg (n * n * B * B); exact this, fun υ hυ k hk t a s ha hs Z => ?_⟩
  have hZ : matrixEntrySupNorm (blockMask₂ β c (inR S0 Z)) ≤ ‖Z‖ := mnorm_le (norm_nonneg _) fun i j => by
    rw [blockMask_apply]; split_ifs
    · exact max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w =>
        (norm_le_pi_norm (Z w i) j).trans ((norm_le_pi_norm (Z w) i).trans (norm_le_pi_norm Z w)))
        (by simp [inR])
    · simp
  set P := (υ.1⁻¹).val * blockMask₂ β c (inR S0 Z) * υ.1.val with hP
  have hPn : matrixEntrySupNorm P ≤ n * n * B * B * ‖Z‖ := conj_le (hb υ (Or.inl hυ)).2 (hb υ (Or.inl hυ)).1 hZ
  have hP2 : P.map (RingHom.snd _ _) = 0 := by
    rw [hP, Matrix.map_mul, Matrix.map_mul, blockMask_map,
      show (inR S0 Z).map (RingHom.snd _ _) = 0 from rfl, blockMask_zero, mul_zero, zero_mul]
  have hr := (mnorm_nonneg' _).trans hPn
  have hQ : matrixEntrySupNorm ((a.1⁻¹).val * P * a.1.val) ≤ Real.exp (-s) * (n * n * B * B * ‖Z‖) := by
    refine mnorm_le (by positivity) fun i j => ?_
    rw [ad_inv ha, ha.2, mul_diagonal, diagonal_mul]
    by_cases hr' : Reg β c i j
    · refine max_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => ?_) ?_
      · show ‖Real.exp (-t i) * (P i j).1 w * Real.exp (t j)‖ ≤ _
        rw [mul_right_comm, ← Real.exp_add, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul (Real.exp_le_exp.2 (by linarith [hs i j hr'])) (((norm_le_pi_norm _ w).trans
          (norm_fst_le _)).trans ((le_mnorm P i j).trans hPn)) (norm_nonneg _) (Real.exp_pos _).le
      · have : (P i j).2 = 0 := congrFun (congrFun hP2 i) j
        simp only [Prod.snd_mul, this, mul_zero, zero_mul, norm_zero]; positivity
    · rw [hP, (hBT υ hυ).2.conj (hBT υ hυ).1 _ hr', mul_zero, zero_mul, norm_zero]; positivity
  have e : cj β c (υ * a * k).1 Z = (k.1⁻¹).val * ((a.1⁻¹).val * P * a.1.val) * k.1.val := by
    simp only [cj, hP, Prod.fst_mul, _root_.mul_inv_rev, Units.val_mul, mul_assoc]
  rw [e]
  exact (conj_le (hb k (Or.inr hk)).2 (hb k (Or.inr hk)).1 hQ).trans_eq (by ring)
theorem core [Nonempty (Fin n)] (e1 : E1Quot F S0 n) (hΦ : Continuous Φ) (hs : FinSmooth Φ)
    (hη : Test η) (hV : ∀ u ∈ β.V F S0, ∀ g, Φ (u * g) = Φ g)
    (hQ : ∀ γ l g, β.HasLeviComponent l γ → Φ (rationalToAdelicGL₃ γ * g) = Φ g)
    (hcusp : Cuspidal (ΓL F S0 (Fin n)) {U | ∃ β' : Blocks n, β'.Finer β ∧ U = β'.V F S0} (conv μ Φ η))
    {A : ℝ} (hA : ∀ ω Ω, IsCompact ω → IsCompact Ω → ∃ C, 0 ≤ C ∧ ∀ υ ∈ ω, ∀ k ∈ Ω, ∀ t a H, IsArchimedeanDiagonal t a →
      (∀ i, |t i| ≤ H) → ‖Φ (υ * a * k)‖ ≤ C * Real.exp (A * H))
    {ω Ω : Set (AdelicGL F S0 (Fin n))} (hω : IsCompact ω) (hΩ : IsCompact Ω)
    (hBT : ∀ υ ∈ ω, IsBlockDiagonalUpperTriangular β υ.1.val ∧ IsBlockDiagonalUpperTriangular β (υ.1⁻¹).val) {c' : Fin n} (h : c < c') (h' : β.blk c = β.blk c')
    (j : ℕ) : ∃ C, 0 ≤ C ∧ ∀ υ ∈ ω, ∀ k ∈ Ω, ∀ t a H s, IsArchimedeanDiagonal t a → (∀ i, |t i| ≤ H) → 0 ≤ s →
      (∀ i j, Reg β c i j → s ≤ t i - t j) →
      ‖conv μ Φ η (υ * a * k)‖ ≤ C * Real.exp (A * H) * Real.exp (-s) ^ j := by
  obtain ⟨ν, E, q, -⟩ := e1 (cut β c c' h h').wt
  obtain ⟨K, hK, hEK⟩ := q.2.2.2
  obtain ⟨B, hB, hx⟩ := reduce (G := conv μ Φ η) (c := c)
    (fun u hu g => by simp only [conv, mul_assoc, hV u hu])
    (fun γ l g hl => by simp only [conv, mul_assoc, hQ γ l _ hl]) (conv_fin hs hη)
    (hK.image continuous_subtype_val) (hω.mul hΩ) (by rintro _ ⟨u, -, rfl⟩; exact u.2)
  choose! x hx1 hx2 using hx
  obtain ⟨C0, hC0, hcj⟩ := norm_conjBlockNilpotent_le_exp_neg (c := c) hω hΩ hBT
  obtain ⟨K', hK', C, hC, hD⟩ := conv_diff (μ := μ) (β := β) (c := c) hΦ hη hB hC0 j
  obtain ⟨C1, hC1, hG⟩ := hA ω _ hω (hΩ.mul (hK'.image (f := fun h => ((h, 1) : AdelicGL F S0 (Fin n)))
    (continuous_id.prodMk continuous_const)))
  refine ⟨C * C1 * C0 ^ j, by positivity, fun υ hυ k hk t a H s ha hH h0 hs' => ?_⟩
  have := mean_zero q.2.2.1 (S := {Y | ‖Y‖ ≤ B}) (x := fun u => x u.1)
    (fun u hu => hx1 _ ⟨u, hEK hu, rfl⟩) _ j (fun Z => conv μ Φ η ((uI β c S0 Z, 1) * (υ * a * k)))
    (fun Z => ?_) (hD (υ * a * k) (C0 * Real.exp (-s)) (C1 * Real.exp (A * H)) (by positivity)
      (mul_le_of_le_one_right hC0 (Real.exp_le_one_iff.2 (by linarith))) (by positivity)
      (hcj υ hυ k hk t a s ha hs') fun h hh => by
        rw [mul_assoc]; exact hG υ hυ _ ⟨k, hk, _, ⟨h, hh, rfl⟩, rfl⟩ t a H ha hH)
  · rw [uI_map_zero, Prod.mk_one_one, one_mul] at this
    exact this.trans_eq (by ring)
  · have e : ∀ᵐ u ∂ν.restrict E, conv μ Φ η (u.1 * ((uI β c S0 Z, 1) * (υ * a * k))) =
        conv μ Φ η ((uI β c S0 (Z + x u.1), 1) * (υ * a * k)) := by
      filter_upwards [ae_restrict_mem₀ q.2.1.nullMeasurableSet] with u hu
      rw [hx2 _ ⟨u, hEK hu, rfl⟩ _ ⟨υ * k, ⟨υ, hυ, k, hk, rfl⟩,
        by simp [piS_uI_eq_one, ad_S ha], by simp [ha.1]⟩, ← mul_assoc, add_comm, uI_map_add]
      simp
    refine ⟨(q.integrableOn ((conv_cont hΦ hη.1 hη.2.1).comp
      (continuous_subtype_val.mul continuous_const))).congr e, ?_⟩
    rw [← integral_congr_ae e]
    exact hcusp _ ⟨_, cut_finer, rfl⟩ ν E q _
end SymplecticTransfer.IteratedFiniteDifferences
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.IteratedFiniteDifferences
open AdelicSymplecticBasics
variable {n : ℕ} {β : Blocks n}
section comb
def Adj (β : Blocks n) (a b : Fin n) : Prop := (a : ℕ) + 1 = b ∧ β.blk a = β.blk b
theorem chain {t : Fin n → ℝ} {x : ℝ} (h : ∀ a b, Adj β a b → x ≤ t a - t b) (d : ℕ) :
    ∀ a b : Fin n, (a : ℕ) + d = b → β.blk a = β.blk b → d * x ≤ t a - t b := by
  induction d with
  | zero => intro a b e _; rw [show a = b from Fin.ext e]; simp
  | succ d ih =>
    intro a b e e'
    let m : Fin n := ⟨a + d, by have := b.2; omega⟩
    have h1 : β.blk a = β.blk m := le_antisymm (β.mono (by simp [m, Fin.le_def]))
      (e' ▸ β.mono (by simp only [m, Fin.le_def]; omega))
    have h2 := ih a m rfl h1
    have h3 := h m b ⟨e, h1 ▸ e'⟩
    push_cast; linarith
theorem chain' {t : Fin n → ℝ} {x : ℝ} (hx : 0 ≤ x) (h : ∀ a b, Adj β a b → -x ≤ t a - t b) {a b : Fin n}
    (hab : a ≤ b) (e : β.blk a = β.blk b) : -(n * x) ≤ t a - t b := by
  have := chain h (b - a) a b (by rw [Fin.le_def] at hab; omega) e
  have h2 : (((b : ℕ) - a : ℕ) : ℝ) ≤ n := by exact_mod_cast (by have := b.2; omega : (b : ℕ) - a ≤ n)
  nlinarith
theorem abs_le_of {t : Fin n → ℝ} {T D : ℝ} (hT : 0 ≤ T) (hD0 : 0 ≤ D)
    (h : ∀ a b, Adj β a b → |t a - t b| ≤ T) (hD : ∀ i, |∑ b : β.B i, t b.1| ≤ D) (a : Fin n) :
    |t a| ≤ D + n * T := by
  have h1 {a b : Fin n} (hab : a ≤ b) (e : β.blk a = β.blk b) : |t a - t b| ≤ n * T := by
    have h2 := chain' (t := t) hT (fun a b e => (abs_le.1 (h a b e)).1) hab e
    have h3 := chain' (t := fun a => -t a) hT (fun a b e => by linarith [(abs_le.1 (h a b e)).2]) hab e
    exact abs_le.2 ⟨h2, by linarith⟩
  have h2 (b : β.B (β.blk a)) : |t a - t b.1| ≤ n * T := by
    rcases le_total a b.1 with e | e
    · exact h1 e b.2.symm
    · rw [abs_sub_comm]; exact h1 e b.2
  have h3 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (s := Finset.univ) fun b _ => h2 b)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at h3
  set m : ℝ := (((Finset.univ : Finset (β.B (β.blk a))).card : ℕ) : ℝ)
  have hm : 1 ≤ m := Nat.one_le_cast.2 (Finset.card_pos.2 ⟨⟨a, rfl⟩, Finset.mem_univ _⟩)
  have h4 := abs_le.1 (hD (β.blk a))
  have h5 := abs_le.1 h3
  refine abs_le.2 ⟨?_, ?_⟩ <;> refine le_of_mul_le_mul_left ?_ (one_pos.trans_le hm) <;> nlinarith
theorem reg_ge {t : Fin n → ℝ} {x : ℝ} (hx : 0 ≤ x) (h : ∀ a b, Adj β a b → -x ≤ t a - t b) {c c' : Fin n}
    (hc : Adj β c c') (a b : Fin n) (r : Reg β c a b) : t c - t c' - 2 * n * x ≤ t a - t b := by
  have e1 : β.blk a = β.blk c := le_antisymm (β.mono r.2.1) (r.1 ▸ β.mono r.2.2.le)
  have h1 := chain' hx h r.2.1 e1
  have h2 := chain' hx h (a := c') (b := b) (by have := r.2.2; have := hc.1; rw [Fin.le_def]; omega)
    (hc.2.symm.trans (e1.symm.trans r.1))
  linarith
end comb
theorem levi_cont {A : Type} [CommRing A] [TopologicalSpace A] :
    Continuous (β.levi : _ → GL (Fin n) A) := by
  refine cont_gl (fun a b => ?_) fun a b => ?_
  · change Continuous fun l : ∀ i, GL (β.B i) A => β.leviMatrix (fun i => (l i).val) a b
    unfold Blocks.leviMatrix
    split_ifs
    exacts [(gl_entry_cont _ _).comp (continuous_apply _), continuous_const]
  · change Continuous fun l : ∀ i, GL (β.B i) A => β.leviMatrix (fun i => ((l i)⁻¹).val) a b
    unfold Blocks.leviMatrix
    split_ifs
    exacts [(gl_inv_entry_cont _ _).comp (continuous_apply _), continuous_const]
theorem isBlockDiagonalUpperTriangular_levi {A : Type} [CommRing A] {l : ∀ i, GL (β.B i) A} (h : ∀ i, UniT (l i)) :
    IsBlockDiagonalUpperTriangular β (β.levi l).val := fun a b hab => by
  rw [Blocks.levi_val, Blocks.leviMatrix] at hab
  split_ifs at hab with e
  · refine ⟨le_of_not_gt fun h' => hab ?_, e.symm⟩
    rw [h _ _ _ (show (⟨b, e⟩ : β.B _) ≤ ⟨a, rfl⟩ from h'.le)]
    exact Matrix.one_apply_ne fun e' => h'.ne' (congrArg Subtype.val e')
  · exact absurd rfl hab
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
def lev (β : Blocks n) : (∀ i, AdelicGL F S0 (β.B i)) →* AdelicGL F S0 (Fin n) where
  toFun y := (β.levi fun i => (y i).1, β.levi fun i => (y i).2)
  map_one' := Prod.ext β.levi.map_one β.levi.map_one
  map_mul' y y' := Prod.ext (β.levi.map_mul (fun i => (y i).1) fun i => (y' i).1)
    (β.levi.map_mul (fun i => (y i).2) fun i => (y' i).2)
theorem lev_cont : Continuous (lev β : (∀ i, AdelicGL F S0 (β.B i)) → _) :=
  (levi_cont.comp (continuous_pi fun i => (continuous_apply i).fst)).prodMk
    (levi_cont.comp (continuous_pi fun i => (continuous_apply i).snd))
theorem lev_ad {t : ∀ i, β.B i → ℝ} {a : ∀ i, AdelicGL F S0 (β.B i)} (h : ∀ i, IsArchimedeanDiagonal (t i) (a i)) :
    IsArchimedeanDiagonal (fun x => t (β.blk x) ⟨x, rfl⟩) (lev β a) := by
  refine ⟨(congrArg β.levi (funext fun i => (h i).1)).trans β.levi.map_one, Matrix.ext fun x y => ?_⟩
  show β.leviMatrix (fun i => (a i).1.val) x y = _
  rw [Blocks.leviMatrix]
  split_ifs with e
  · rw [(h _).2, diagonal_apply, diagonal_apply]; simp
  · rw [diagonal_apply_ne]; rintro rfl; exact e rfl
theorem lev_same {A : Type} [CommRing A] {l : ∀ i, GL (β.B i) A} {p : GL (Fin n) A} (h : β.HasLeviComponent l p) :
    Rad β.wt (p * (β.levi l)⁻¹).val := mem_unipotentRadicalGL.1 (Blocks.hasLeviComponent_iff_mul_inv_mem.1 h)
theorem lev_inv {G : AdelicGL F S0 (Fin n) → ℂ} (hV : ∀ u ∈ β.V F S0, ∀ g, G (u * g) = G g)
    (hQ : ∀ γ l g, β.HasLeviComponent l γ → G (rationalToAdelicGL₃ γ * g) = G g) {y p} (h : InQA β y p) (γ : ∀ i, GL (β.B i) F) (g) :
    G (p * g) = G (lev β (fun i => rationalToAdelicGL₃ (γ i) * (y i).1) * g) := by
  have h1 : InQA β y p := h
  have h2 := ((Blocks.hasLeviComponent_levi γ).map (toSemilocalRing F S0)).mul h.1
  have h3 := ((Blocks.hasLeviComponent_levi γ).map (toFiniteAdelesAway F S0)).mul h.2
  have h4 : rationalToAdelicGL₃ (β.levi γ) * p * (lev β (fun i => rationalToAdelicGL₃ (γ i) * (y i).1))⁻¹ ∈ β.V F S0 :=
    mem_adelicRadicalGL_iff.2 ⟨lev_same h2, lev_same h3⟩
  rw [← hQ _ _ (p * g) (Blocks.hasLeviComponent_levi γ), ← hV _ h4 (lev β _ * g)]
  congr 1; group
theorem ad_det {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {t : ι → ℝ} {a : AdelicGL F S0 ι}
    (h : IsArchimedeanDiagonal t a) : abDet a = Real.exp (Fintype.card (InfinitePlace F) * ∑ i, t i) := by
  rw [abDet, h.1, h.2, det_diagonal, Units.val_one, det_one, finiteAdelicAbs_one, mul_one, semilocalAbs, Real.exp_nat_mul,
    Real.exp_sum]
  simp [Prod.fst_prod, Prod.snd_prod, Finset.abs_prod]
theorem sum_bd {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {Ω : Set (AdelicGL F S0 ι)}
    (hΩ : IsCompact Ω) : ∃ D, 0 ≤ D ∧ ∀ υ : AdelicGL F S0 ι, υ.1.val.det = 1 → υ.2.val.det = 1 →
      ∀ t a, ∀ k ∈ Ω, IsArchimedeanDiagonal t a →
      abDet (υ * a * k) = 1 → |∑ i, t i| ≤ D := by
  obtain ⟨D, hD⟩ := hΩ.exists_bound_of_continuousOn (f := fun k => Real.log (abDet k))
    (abDet_cont.log fun k => (abDet_pos k).ne').continuousOn
  refine ⟨max D 0, le_max_right _ _, fun υ h1 h2 t a k hk ha e => le_max_of_le_left ?_⟩
  rw [abDet_mul, abDet_mul, ad_det ha, abDet, h1, h2, semilocalAbs_one, finiteAdelicAbs_one, one_mul, one_mul] at e
  have e' := congrArg Real.log e
  rw [Real.log_mul (Real.exp_pos _).ne' (abDet_pos k).ne', Real.log_exp, Real.log_one] at e'
  have h3 := hD k hk
  rw [Real.norm_eq_abs, ← neg_eq_of_add_eq_zero_right e', abs_neg, abs_mul, Nat.abs_cast] at h3
  exact (le_mul_of_one_le_left (abs_nonneg _) (Nat.one_le_cast.2 Fintype.card_pos)).trans h3
end SymplecticTransfer.IteratedFiniteDifferences
namespace SymplecticTransfer
open IteratedFiniteDifferences
theorem tDecay : TDecay := by
  intro F _ _ _ S0 n hn e1 e2 β μ hμ Φ η hΦ hg hs hη hV hQ hcusp Ω hΩ
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  choose ω Ω' c hω hΩ' hU hS using fun i => e2 (β.B i)
  choose D hD0 hD using fun i => sum_bd (hΩ' i)
  have hω0 := (isCompact_univ_pi hω).image (lev_cont (β := β))
  have hΩ0 := ((isCompact_univ_pi hΩ').image (lev_cont (β := β))).mul hΩ
  have hU1 (i) (υ) (h : υ ∈ ω i) : UniT υ.1 := fun a b e => (hU i υ h a b e).1
  have hU2 (i) (υ) (h : υ ∈ ω i) : UniT υ.2 := fun a b e => (hU i υ h a b e).2
  obtain ⟨A, hA0, hA⟩ := growth hg
  obtain ⟨j, hj⟩ := exists_nat_ge (A * n)
  choose! C hC0 hC using fun (c c' : Fin n) (h : Adj β c c') => core e1 hΦ hs hη hV hQ hcusp hA hω0 hΩ0
    (by
      rintro _ ⟨υ, hυ, rfl⟩
      exact ⟨isBlockDiagonalUpperTriangular_levi fun i => hU1 i _ (hυ i trivial),
        isBlockDiagonalUpperTriangular_levi (l := fun i => (υ i).1⁻¹) fun i => (hU1 i _ (hυ i trivial)).inv⟩)
    (c := c) (c' := c') (by have := h.1; rw [Fin.lt_def]; omega) h.2 j
  obtain ⟨Cb, -, hCb⟩ := hA _ _ hω0 (hΩ0.mul (hη.2.1.isCompact.image
    (f := fun h => ((h, 1) : AdelicGL F S0 (Fin n))) (continuous_id.prodMk continuous_const)))
  set c0 := ∑ i, |c i|
  have hc0 : 0 ≤ c0 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set D0 := ∑ i, D i
  refine ⟨max (Cb * Real.exp (A * (D0 + n * ((2 * n + 1) * c0))) * ∫ h, ‖η h‖ ∂μ)
    ((∑ p : Fin n × Fin n, |C p.1 p.2|) * Real.exp (A * D0 + j * (2 * n * c0))), fun y p hp g hg => ?_⟩
  choose γ υ hυ t a k hk ha ht e using fun i => hS i (y i).1
  rw [lev_inv (G := conv μ Φ η) (fun u hu g => by simp only [conv, mul_assoc, hV u hu])
    (fun γ l g hl => by simp only [conv, mul_assoc, hQ γ l _ hl]) hp γ,
    show (fun i => rationalToAdelicGL₃ (γ i) * (y i).1) = υ * a * k from funext e, map_mul, map_mul, mul_assoc _ _ g]
  have m1 : lev β υ ∈ lev β '' Set.univ.pi ω := ⟨υ, fun i _ => hυ i, rfl⟩
  have m2 : lev β k * g ∈ lev β '' Set.univ.pi Ω' * Ω := ⟨_, ⟨k, fun i _ => hk i, rfl⟩, g, hg, rfl⟩
  have had := lev_ad ha
  set T : Fin n → ℝ := fun x => t (β.blk x) ⟨x, rfl⟩
  have hT (i) (x : β.B i) : T x.1 = t i x := by obtain ⟨x, rfl⟩ := x; rfl
  have hlo : ∀ a b, Adj β a b → -c0 ≤ T a - T b := fun a b h => by
    have h1 := ht (β.blk a) ⟨a, rfl⟩ ⟨b, h.2.symm⟩ ⟨by
      have := h.1; show a < b; rw [Fin.lt_def]; omega, fun x h1 h2 => by
        have := h.1
        have h1' : (a : ℕ) < x.1 := h1
        have h2' : (x.1 : ℕ) < b := h2
        omega⟩
    rw [← hT, ← hT] at h1
    have h2 : |c (β.blk a)| ≤ c0 := Finset.single_le_sum (f := fun i => |c i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    linarith [le_abs_self (c (β.blk a))]
  have hsum (i) : |∑ b : β.B i, T b.1| ≤ D0 := by
    simp only [hT]
    refine (hD i _ (hU1 i _ (hυ i)).det (hU2 i _ (hυ i)).det _ _ _ (hk i) (ha i) ?_).trans
      (Finset.single_le_sum (fun i _ => hD0 i) (Finset.mem_univ _))
    rw [← e, abDet_mul, adelicAbsDet_rationalGL, mem_normOneAdelicGL_iff.1 (y i).2, one_mul]
  have hD00 : 0 ≤ D0 := Finset.sum_nonneg fun i _ => hD0 i
  have hnc : 0 ≤ n * c0 := by positivity
  by_cases hcase : ∀ a b, Adj β a b → T a - T b ≤ (2 * n + 1) * c0
  · refine le_max_of_le_left (conv_base hη.1 hη.2.1 fun h hh => ?_)
    rw [mul_assoc]
    exact hCb _ m1 _ ⟨_, m2, _, ⟨h, hh, rfl⟩, rfl⟩ T _ _ had (abs_le_of (by positivity) hD00
      (fun a b h => abs_le.2 ⟨by linarith [hlo a b h], hcase a b h⟩) hsum)
  · push Not at hcase
    obtain ⟨a0, b0, h0, h0'⟩ := hcase
    obtain ⟨⟨x, x'⟩, hx, hmax⟩ := Set.exists_max_image {p : Fin n × Fin n | Adj β p.1 p.2}
      (fun p => T p.1 - T p.2) (Set.toFinite _) ⟨(a0, b0), h0⟩
    have h1 : (2 * n + 1) * c0 < T x - T x' := h0'.trans_le (hmax (a0, b0) h0)
    have h2 : 0 ≤ T x - T x' := by linarith
    refine le_max_of_le_right ((hC x x' hx _ m1 _ m2 T _ _ (T x - T x' - 2 * n * c0) had
      (abs_le_of h2 hD00 (fun a b h => abs_le.2 ⟨by linarith [hlo a b h], hmax (a, b) h⟩) hsum)
      (by linarith) (reg_ge hc0 hlo hx)).trans ?_)
    rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    refine mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun p : Fin n × Fin n => |C p.1 p.2|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (x, x'))))
      (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right hj h2]
end SymplecticTransfer
end
end
