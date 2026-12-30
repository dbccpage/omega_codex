import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.FiniteOrderTwistDensity₂
open ArtinSoluble ArtinAllFieldsProofs.Z

variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G]

theorem witt_norm (a : ArtinSoluble.Z.K.Witt p) : ‖(a : ℂ_[p])‖ ≤ 1 := by
  have h : closure (↑(Subring.closure {z : ℂ_[p] | ∃ n : ℕ, ¬ p ∣ n ∧ z ^ n = 1}) : Set ℂ_[p]) ⊆ {z | ‖z‖ ≤ 1} := by
    refine closure_minimal ?_ (isClosed_le continuous_norm continuous_const)
    intro z hz
    induction hz using Subring.closure_induction with
    | mem x hx =>
      obtain ⟨n, hn, e⟩ := hx
      have n0 : n ≠ 0 := fun h => hn (h ▸ dvd_zero p)
      have := congrArg norm e
      rw [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) n0] at this
      exact this.le
    | zero => simp
    | one => simp
    | add x y _ _ hx hy => exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
    | neg x _ hx => simpa using hx
    | mul x y _ _ hx hy =>
      exact (norm_mul x y).trans_le (mul_le_one₀ hx (norm_nonneg _) hy)
  exact h a.2

def levelRiemannSum (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) (U : OpenSubgroup G) (f : G ⧸ U.toSubgroup → ℂ_[p]) : ℂ_[p] :=
  (ArtinSoluble.Iwasawa.proj U θ).coeff.sum fun g a => (a : ℂ_[p]) * f g

theorem riemannSum_pushforward (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) {U V : OpenSubgroup G} (h : U ≤ V)
    (f : G ⧸ V.toSubgroup → ℂ_[p]) :
    levelRiemannSum θ V f = levelRiemannSum θ U fun x => f (QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id G) h x) := by
  simp only [levelRiemannSum, ← ArtinSoluble.Iwasawa.transition_proj h θ]
  induction ArtinSoluble.Iwasawa.proj U θ using ArtinSoluble.Iwasawa.Level.induction with
  | single g a =>
    rw [ArtinSoluble.Iwasawa.transition_single, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    rfl
  | add x y hx hy =>
    rw [map_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (by simp)
      (by intros; push_cast; ring), Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring), hx, hy]

theorem riemannSum_const_mul (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) (U : OpenSubgroup G) (c : ℂ_[p])
    (f : G ⧸ U.toSubgroup → ℂ_[p]) : levelRiemannSum θ U (fun x => c * f x) = c * levelRiemannSum θ U f := by
  simp only [levelRiemannSum, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _

theorem riemannSum_sub (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) (U : OpenSubgroup G)
    (f g : G ⧸ U.toSubgroup → ℂ_[p]) : levelRiemannSum θ U (fun x => f x - g x) = levelRiemannSum θ U f - levelRiemannSum θ U g := by
  simp only [levelRiemannSum, Finsupp.sum, mul_sub, Finset.sum_sub_distrib]

theorem riemannSum_sum {ι : Type*} (s : Finset ι) (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) (U : OpenSubgroup G)
    (f : ι → G ⧸ U.toSubgroup → ℂ_[p]) : levelRiemannSum θ U (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, levelRiemannSum θ U (f i) := by
  simp only [levelRiemannSum, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem riemannSum_indicator (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) (U : OpenSubgroup G) (d : G ⧸ U.toSubgroup) :
    levelRiemannSum θ U (fun x => if x = d then 1 else 0) = ((ArtinSoluble.Iwasawa.proj U θ).coeff d : ℂ_[p]) := by
  simp only [levelRiemannSum, Finsupp.sum, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h
    rw [Finsupp.notMem_support_iff.1 h]; rfl

theorem norm_riemannSum_le (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) (U : OpenSubgroup G) {C : ℝ} (hC : 0 ≤ C)
    (f : G ⧸ U.toSubgroup → ℂ_[p]) (hf : ∀ x, ‖((ArtinSoluble.Iwasawa.proj U θ).coeff x : ℂ_[p]) * f x‖ ≤ C) :
    ‖levelRiemannSum θ U f‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun x _ => hf x

variable [IsTopologicalGroup G] [CompactSpace G]

theorem norm_char {χ : G →* ℂ_[p]ˣ} (hχ : Cont χ) (g : G) : ‖(χ g : ℂ_[p])‖ = 1 := by
  obtain ⟨B, hB⟩ := (isCompact_range (continuous_norm.comp hχ)).bddAbove
  have key : ∀ g, ‖(χ g : ℂ_[p])‖ ≤ 1 := by
    intro g
    by_contra h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B (not_le.1 h)
    have := hB ⟨g ^ n, rfl⟩
    simp only [Function.comp_apply, map_pow, Units.val_pow_eq_pow_val, norm_pow] at this
    linarith
  refine le_antisymm (key g) ?_
  have e : (χ g : ℂ_[p]) * (χ g⁻¹ : ℂ_[p]) = 1 := by rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  have := congrArg norm e
  rw [norm_mul, norm_one] at this
  nlinarith [key g⁻¹, norm_nonneg (χ g : ℂ_[p]), norm_nonneg (χ g⁻¹ : ℂ_[p])]

theorem close_of_mem {χ : G →* ℂ_[p]ˣ} (hχ : Cont χ) {V : OpenSubgroup G} {r : ℝ}
    (hV : ∀ g ∈ V, ‖(χ g : ℂ_[p]) - 1‖ ≤ r) {x y : G}
    (e : (x : G ⧸ V.toSubgroup) = (y : G ⧸ V.toSubgroup)) : ‖(χ x : ℂ_[p]) - χ y‖ ≤ r := by
  have h : (χ x : ℂ_[p]) - χ y = - (χ x : ℂ_[p]) * ((χ (x⁻¹ * y) : ℂ_[p]) - 1) := by
    rw [neg_mul, mul_sub, mul_one, ← Units.val_mul, ← map_mul, mul_inv_cancel_left]; ring
  rw [h, norm_mul, norm_neg, norm_char hχ, one_mul]
  exact hV _ (QuotientGroup.eq.1 e)

theorem norm_riemannSum_character_sub_le (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) {χ : G →* ℂ_[p]ˣ} (hχ : Cont χ) {U V : OpenSubgroup G}
    (h : U ≤ V) {r : ℝ} (hr : 0 ≤ r) (hV : ∀ g ∈ V, ‖(χ g : ℂ_[p]) - 1‖ ≤ r) :
    ‖levelRiemannSum θ U (fun g => (χ g.out : ℂ_[p])) - levelRiemannSum θ V (fun g => (χ g.out : ℂ_[p]))‖ ≤ r := by
  rw [riemannSum_pushforward θ h, ← riemannSum_sub]
  refine norm_riemannSum_le θ U hr _ fun x => ?_
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (witt_norm _)).trans ?_)
  refine close_of_mem hχ hV ?_
  rw [QuotientGroup.out_eq']
  induction x using QuotientGroup.induction_on with
  | H z =>
    show (((z : G ⧸ U.toSubgroup).out : G) : G ⧸ V.toSubgroup) = (z : G ⧸ V.toSubgroup)
    exact QuotientGroup.eq.2 (h (QuotientGroup.eq.1 (QuotientGroup.out_eq' (z : G ⧸ U.toSubgroup))))

variable [TotallyDisconnectedSpace G]

theorem exists_open_le {W : Set G} (hW : W ∈ 𝓝 (1 : G)) : ∃ U : OpenSubgroup G, (U : Set G) ⊆ W := by
  obtain ⟨O, hO, oO, o1⟩ := mem_nhds_iff.1 hW
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oO o1
  exact ⟨N.toOpenSubgroup, fun x hx => hO (hN hx)⟩

theorem exists_small {χ : G →* ℂ_[p]ˣ} (hχ : Cont χ) {r : ℝ} (hr : 0 < r) :
    ∃ U : OpenSubgroup G, ∀ g ∈ U, ‖(χ g : ℂ_[p]) - 1‖ ≤ r := by
  have hc : Continuous fun g : G => ‖(χ g : ℂ_[p]) - 1‖ := continuous_norm.comp (hχ.sub continuous_const)
  obtain ⟨U, hU⟩ := exists_open_le ((hc.tendsto 1).eventually (eventually_le_nhds (show ‖(χ 1 : ℂ_[p]) - 1‖ < r by simpa using hr)))
  exact ⟨U, fun g hg => hU hg⟩

theorem inv_p_pos : 0 < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)

theorem inv_p_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)

theorem val_spec (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) {χ : G →* ℂ_[p]ˣ} (hχ : Cont χ) : HasVal θ χ (val θ χ) := by
  apply Classical.epsilon_spec
  set r : ℕ → ℝ := fun n => (p : ℝ)⁻¹ ^ n with hr
  have rpos : ∀ n, 0 < r n := fun n => pow_pos inv_p_pos n
  choose U hU using fun n => exists_small hχ (rpos n)
  let s : OpenSubgroup G → ℂ_[p] := fun V => levelRiemannSum θ V fun g => (χ g.out : ℂ_[p])
  have key : ∀ n V, (∀ g ∈ V, ‖(χ g : ℂ_[p]) - 1‖ ≤ r n) → ∀ m, n ≤ m → ‖s V - s (U m)‖ ≤ r n := by
    intro n V hV m hm
    have hUm : ∀ g ∈ U m, ‖(χ g : ℂ_[p]) - 1‖ ≤ r n := fun g hg =>
      (hU m g hg).trans (pow_le_pow_of_le_one inv_p_pos.le inv_p_lt_one.le hm)
    have a := norm_riemannSum_character_sub_le θ hχ (inf_le_left : V ⊓ U m ≤ V) (rpos n).le hV
    have b := norm_riemannSum_character_sub_le θ hχ (inf_le_right : V ⊓ U m ≤ U m) (rpos n).le hUm
    rw [norm_sub_rev] at a
    rw [← sub_add_sub_cancel (s V) (s (V ⊓ U m)) (s (U m))]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  have hc : CauchySeq fun n => s (U n) :=
    cauchySeq_of_le_geometric (p : ℝ)⁻¹ 1 inv_p_lt_one fun n => by
      rw [dist_eq_norm, one_mul]; exact key n _ (hU n) (n + 1) n.le_succ
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨v, fun n V hV => le_of_tendsto' ((tendsto_const_nhds.sub ((tendsto_add_atTop_iff_nat n).2 hv)).norm)
    fun m => key n V hV (m + n) (Nat.le_add_left _ _)⟩

theorem exists_card_ortho (Q : Type) [CommGroup Q] [Finite Q] :
    ∃ s : Finset (Q →* ℂ_[p]ˣ), s.Nonempty ∧ ∀ d x : Q,
      (s.card : ℂ_[p]) * (if x = d then 1 else 0) = ∑ e ∈ s, (e d⁻¹ : ℂ_[p]) * (e x : ℂ_[p]) := by
  have : NeZero ((Monoid.exponent Q : ℕ) : ℂ_[p]) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨f⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Q ℂ_[p]
  have : Finite (Q →* ℂ_[p]ˣ) := Finite.of_equiv Q f.toEquiv.symm
  have := Fintype.ofFinite (Q →* ℂ_[p]ˣ)
  refine ⟨Finset.univ, Finset.univ_nonempty, fun d x => ?_⟩
  simp only [← Units.val_mul, ← map_mul]
  by_cases h : x = d
  · subst h; simp
  rw [if_neg h, mul_zero]
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Q ℂ_[p]
    (show d⁻¹ * x ≠ 1 from fun e => h (inv_mul_eq_one.1 e).symm)
  set y := d⁻¹ * x
  have key : (φ y : ℂ_[p]) * ∑ e : Q →* ℂ_[p]ˣ, (e y : ℂ_[p]) = ∑ e : Q →* ℂ_[p]ˣ, (e y : ℂ_[p]) := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft φ) _ _ fun e => by simp
  have h1 : (φ y : ℂ_[p]) - 1 ≠ 0 := sub_ne_zero.2 fun e => hφ (Units.ext e)
  exact ((mul_eq_zero.1 (by rw [sub_mul, key, one_mul, sub_self] :
    ((φ y : ℂ_[p]) - 1) * ∑ e : Q →* ℂ_[p]ˣ, (e y : ℂ_[p]) = 0)).resolve_left h1).symm

end ArtinAllFieldsLemmas.FiniteOrderTwistDensity₂
