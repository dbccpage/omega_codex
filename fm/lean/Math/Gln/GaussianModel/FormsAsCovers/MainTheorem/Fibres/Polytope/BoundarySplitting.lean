import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Polytope.PowerRank
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Polytope.NarrowSubquotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.SheafDescent

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Polytope
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing Grand.GradedComplexes FormsAsCovers.Bound.Layers FormsAsCovers.Language Real Finset Filter FormsAsCovers.Summit.Transport FormsAsCovers.Summit.Transport.Frame
open FormsAsCovers.Boundary.Hodge (mulBy rank_slice rank_le_epi rank_le_mono rankAt_id mass_le_rk)
open FormsAsCovers.Summit.Robustness.Hodge (factors)
open FormsAsCovers.Shear (tw)
open Grand.Limit (Divisors IsConvex)

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {α β γ η : ℝ} {X : 𝔸.Mod R} {y : Form 𝒜}

theorem isZero_of_kills (k : Kills y (𝟙 X.obj)) (x : y.cen = 1) (g : y.g = 0) : IsZero X := by
  have i := Descent.isIso_times_one X.obj
  rw [← x, ← g] at i
  exact FinPart.isZero_iff.2 (IsZero.of_mono_eq_zero (Descent.times y.cen y.g X.obj) (kills_id.1 k))

theorem exists_kernel (low : σ.Lowers σ.toSlicing (tw 𝔸 R y.g).obj η) (b : σ.Between α β X) (turn : η ∈ Set.Icc 0 1) (le : γ - β ∈ Set.Icc 0 1)
    (long : α ≤ γ) (short : γ + η ≤ α + 2 * π / 3) : ∃ N I, IsExt N X I ∧ σ.Between α γ N ∧ σ.Between (α - η) β I ∧ Kills y (𝟙 N.obj) ∧
      σ.rk (γ - π + π / 2) I ≤ rankAt σ (γ - π) (mulBy y X) ∧
        ∀ z : Form 𝒜, σ.Lowers σ.toSlicing (tw 𝔸 R z.g).obj (γ - β) → Kills (y * z) (𝟙 X.obj) → Kills z (𝟙 I.obj) := by
  have := pi_gt_three; obtain ⟨_, _⟩ := turn; obtain ⟨_, _⟩ := le
  obtain ⟨C, g, t⟩ := IsTri.cone (mulBy y X)
  have up : σ.above (α - η) ((tw 𝔸 R y.g).obj X) := low b.1
  obtain ⟨I, p, i, e, -, t₁, q, t₂⟩ := σ.exists_image (θ := γ - π) t b.2.mono up.mono
  have mid : σ.Between (α - η) β I := ⟨t₁.isExt.above₁ up (σ.above_hi ..), t₂.isExt.below₂ b.2 (σ.below_lo ..).mono⟩
  obtain ⟨v, t₂⟩ := t₂.inv
  have top := (σ.below_lo (γ - π) C).shift (θ := γ) (-1)
  refine ⟨_, I, t₂.isExt, ⟨t₂.isExt.above₁ b.1 mid.1, top⟩, mid, Kills.of_comp t₂ low top mid.1 ?_, ?_, fun z l k => ?_⟩
  · exact congrArg (·.hom) (show v ≫ mulBy y X = 0 by rw [← e, t₂.zero_assoc, zero_comp])
  · grw [← rankAt_id, rank_le_epi t₂, σ.rk_of_below top, Category.comp_id, rank_le_mono t₁, σ.rk_of_above (σ.above_hi ..), e, add_zero, add_zero]
  rw [kills_mul, Category.id_comp, show X.obj.times y.cen y.g = p.hom ≫ i.hom from congrArg (·.hom) e.symm] at k
  exact Kills.of_comp t₁ l mid.2 (σ.above_hi ..) (Kills.of_comp' t₂ l top up k)

end

variable {P : Type} [Divisors P] {d m : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h k Z : Deg H} {σ : Stability (Y.Cx H)}
  {C c θ φ κ B ε ω : ℝ} {z : Fin (d + 1) → ℂ} {t : Test H} {N E I : Y.Cx H}

omit [NeZero d] in
theorem dom_smul {x : ℝ} (nef : h ∈ (Y.all.rich H).nef) (dom : Dom (Y.all.rich H) (c⁻¹ • h) Z) (p : 0 ≤ x) (l : x ≤ c) : Dom (Y.all.rich H) h (x • Z) :=
  (Dom.of_le (x := x * c⁻¹) (g := x • Z) nef (dom.smul p).congr (mul_inv_le_one_of_le₀ l (p.trans l))).congr

irreducible_def stepCostConstant (d m : ℕ) (C : ℝ) : ℝ := |2 * (cost d 1 * ((cutCostErrorConstant d C + 1) * cost d m))|

section
variable (f : IsSharp (Y.all.rich H) ((m : ℝ) • h) C z σ) (nef : h ∈ (Y.all.rich H).nef) (coarse : 8 * C ≤ m)
include f nef coarse

theorem IsSlim.cut (s : IsSlim h κ ω E) (e : IsExt N E I) (lo : σ.below (φ + 2 * π / 3) N) (hi : σ.above φ I) :
    IsSlim h κ (stepCostConstant d m C * ω) N ∧ IsSlim h κ (stepCostConstant d m C * ω) I :=
  have b := f.cut (moves Y H) e lo hi
  have key {F} (b : Below (Y.all.rich H) ((m : ℝ) • h) (cutCostErrorConstant d C + 1) 1 F E) : IsSlim h κ (stepCostConstant d m C * ω) F :=
    (s.below nef (b.of_smul nef (by linarith [f.one_le]))).mono (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (stepCostConstant_def ..).ge) s.nonneg)
  ⟨key (b.mono (by simp)), key (b.third e)⟩

omit nef [NeZero d] in
theorem lowers_of {x : ℝ} {g} (p : 0 ≤ x) (dom : Dom (Y.all.rich H) (x • h) g) (l : x / 8 ≤ φ) : σ.Lowers σ.toSlicing (tw _ _ g).obj φ :=
  have : (0 : ℝ) < m := by linarith [f.one_le]
  ((f.turns (δ := x / m) (by positivity) (by rwa [smul_smul, div_mul_cancel₀ _ this.ne'])).mono (by grw [← l]; field_simp; nlinarith)).above

variable {J : ℕ} (pass : Passes h k σ (θ + 5 * π / 24) c) (pos : 0 ≤ Z.1) (dom : Dom (Y.all.rich H) ((J + 1 : ℝ)⁻¹ • h) Z) (edge : Tamed X t {Z.1} h κ 0 ε)
include pass pos dom edge

set_option maxHeartbeats 800000 in
theorem abs_le_layers {n : ℕ} (few : n ≤ J) (b : σ.Between (θ - 1 / 8 + n * ((J + 1 : ℝ)⁻¹ / 8)) (θ + 5 * π / 12) E) (kills : Kills ((Y.all.cox H).form Z ^ n) (𝟙 E.obj))
    (cures : EventuallyRemovesDefect (Y.all.rich H) σ (θ + 5 * π / 24) k offField E) (slim : IsSlim h κ ω E) :
    |value t E| ≤ c * ε * (stepCostConstant d m C * ω) * ∑ i ∈ range n, stepCostConstant d m C ^ i := by
  have := pi_gt_three; have := pi_le_four
  have η0 : 0 ≤ (J + 1 : ℝ)⁻¹ := by positivity
  have η1 : (J + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  induction n generalizing E ω with
  | zero => simpa using (additive_value t).zero (isZero_of_kills kills (by rw [pow_zero]; rfl) (by rw [pow_g, zero_smul]))
  | succ n ih =>
    have rest := mul_nonneg n.cast_nonneg η0
    have small : n * (J + 1 : ℝ)⁻¹ ≤ 1 := mul_inv_le_one_of_le₀ (by norm_cast; omega) (by positivity)
    rw [Nat.cast_succ, add_one_mul] at b
    obtain ⟨N, I, e, bN, bI, zero, -, next⟩ := exists_kernel (y := (Y.all.cox H).form Z) (γ := θ + π / 2) (lowers_of f coarse η0 dom le_rfl) b
      ⟨by positivity, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by linarith)
    obtain ⟨sN, sI⟩ := slim.cut f nef coarse e (bN.2.mono (by linarith)) bI.1
    have inner := ih (by omega) (bI.mono (by linarith) le_rfl)
      (next _ (lowers_of f coarse rest ((dom.smul n.cast_nonneg).congr (by module) (by rw [pow_g, Nat.cast_smul_eq_nsmul]; rfl)) (by linarith)) (by rwa [← pow_succ']))
      (cures.quot f (isDefect_field (Set.mem_univ _)) e (bN.2.mono (by linarith))) sI
    have outer := pass edge (Set.finite_singleton _) (forall_eq.2 pos) (Set.forall_mem_insert.2 ⟨cures.sub f (isDefect_field (.zero (zero_mem _))) e (bI.1.mono (by linarith)),
      Set.forall_mem_image.2 fun g (eq : _ = _) => by
        rw [Subtype.ext eq, ← show ((Y.all.cox H).form Z).x = Y.all.of Z 1 from ite_eq_left pos]
        exact .of_sec (x := ((Y.all.cox H).form Z).cen) (bN.mono (by linarith) (by linarith)) (ObjectProperty.hom_ext _ (kills_id.1 zero))⟩) (bN.mono (by linarith) (by linarith)) sN
    grw [additive_value t e, abs_add_le, inner, outer, geom_sum_succ]; linarith only

set_option maxHeartbeats 800000 in
theorem abs_le_slice (c0 : 0 ≤ c) (inner : Tamed X t ∅ h κ B ε) (cures : EventuallyRemovesDefect (Y.all.rich H) σ (θ + 5 * π / 24) k offField E) (slim : IsSlim h κ ω E) :
    |value t (σ.slice θ (θ + π / 4) E)| ≤ c * B * (cost d 1 * (C * (2 * rankAt σ (θ + 5 * π / 12 - π) (mulBy ((Y.all.cox H).form Z ^ J) E)))) +
      c * ε * (stepCostConstant d m C ^ 3 * ω) * ∑ i ∈ range (J + 1), stepCostConstant d m C ^ i := by
  have := pi_gt_three; have := pi_le_four; have C1 := f.one_le; have := cost_twist_constant_pos d 1; have := inner.nonneg.1
  have field : IsDefect {g | Dom (Y.all.rich H) 0 g} (offField (Y := Y)) := isDefect_field (.zero (zero_mem _))
  have small : J * (J + 1 : ℝ)⁻¹ ≤ 1 := mul_inv_le_one_of_le₀ (by simp) (by positivity)
  have low : σ.Lowers σ.toSlicing (tw _ _ ((Y.all.cox H).form Z ^ J).g).obj (1 / 8) :=
    lowers_of (x := J * (J + 1 : ℝ)⁻¹) f coarse (by positivity) ((dom.smul J.cast_nonneg).congr (by module) (by rw [pow_g, Nat.cast_smul_eq_nsmul]; rfl)) (by linarith)
  have top := σ.cuts (θ + π / 4) E; have bottom := σ.cuts_lo (show θ ≤ θ + π / 4 by linarith) E
  replace cures := (cures.sub f field top.isExt top.above.mono).quot f field bottom.isExt bottom.below.mono
  obtain ⟨N, I, e, bN, bI, zero, rank, -⟩ := exists_kernel (γ := θ + 5 * π / 12) low (σ.between_slice θ (θ + π / 4) E) (by norm_num) ⟨by linarith, by linarith⟩
    (by linarith) (by linarith)
  obtain ⟨sN, sI⟩ := ((slim.cut f nef coarse top.isExt top.below.mono top.above).1.cut f nef coarse bottom.isExt bottom.below.mono bottom.above).2.cut f nef coarse e
    (bN.2.mono (by linarith)) bI.1
  have outer := abs_le_layers f nef coarse pass pos dom edge le_rfl (bN.mono (by linarith) le_rfl) zero (cures.sub f field e (bI.1.mono (by linarith))) sN
  have image := pass inner Set.finite_empty nofun (by simpa [defects] using cures.quot f field e (bN.2.mono (by linarith))) (bI.mono (by linarith) (by linarith)) sI
  generalize (Y.all.cox H).form Z ^ J = y at rank low
  have mass : σ.mass I ≤ 2 * rankAt σ (θ + 5 * π / 12 - π) (mulBy y E) := by
    obtain ⟨_, p, tri⟩ := bottom.isExt
    grw [rank_le_epi tri, σ.rk_of_below bottom.below, comp_mulBy, FormsAsCovers.Boundary.Hodge.rankAt_left, rank_le_mono ((σ.isTri (θ + π / 4) E).map (tw _ _ y.g)),
      σ.rk_of_above (low (σ.above_hi ..)) (by linarith), ← comp_mulBy, FormsAsCovers.Boundary.Hodge.rankAt_right] at rank
    linarith only [rank, mass_le_rk (θ := θ + 5 * π / 12 - π + π / 2) (bI.mono (by linarith) (by linarith))]
  grw [additive_value t e, abs_add_le, outer, image, size_le (K := 1) f.ample.nef (a := h) ((Dom.of_abs (x := 1) (y := m) nef (by rw [abs_one]; linarith)).congr), f.le_mass, mass,
    geom_sum_succ]
  linarith only

end

set_option maxHeartbeats 800000 in
theorem exists_split_le (d : ℕ) [NeZero d] : ∃ C ≥ 0, ∀ J : ℕ, ∃ Λ ≥ 0, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {h q Z : Deg H} {t κ B ε ω ρ} {E : Y.Cx H},
    X.IsBig H → IsAmple (Y.all.rich H) h → IsAmple (Y.all.rich H) q → 0 ≤ Z.1 → Dom (Y.all.rich H) ((↑(J * smallRankExponent d) + 1 : ℝ)⁻¹ • h) Z → Tamed X t ∅ h κ B ε →
      Tamed X t {Z.1} h κ 0 ε → IsFine ∅ q E → IsSlim h κ ω E → IsFaint h ((Y.all.cox H).form Z ^ J) ρ E → |value t E| ≤ C * B * ρ + Λ * ε * ω := by
  obtain ⟨C, z, one, sum, sharp⟩ := exists_sharp d
  obtain ⟨m, pass, coarse⟩ := ((eventually_passes d C sum).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 * C))).exists
  obtain ⟨c, c0, pass⟩ := ((eventually_ge_atTop 0).and ((range (8 * (d + 1))).eventually_all.2 fun n _ => pass ((n - 4 * (d + 1) : ℤ) * (π / 4) + 5 * π / 24) fun e => by
    obtain ⟨k, e⟩ := cos_eq_zero_iff.1 e
    have : 6 * (n - 4 * (d + 1) : ℤ) + 5 = 12 * (2 * k + 1) := Int.cast_injective (α := ℝ) (mul_right_cancel₀ pi_ne_zero (by push_cast at e ⊢; linarith only [e]))
    omega)).exists
  have := cost_twist_constant_pos d 1; have := cost_twist_constant_pos d m; have := smallRankCostConstant_nonneg (r := d); have S0 : 0 ≤ stepCostConstant d m C := stepCostConstant_def .. ▸ abs_nonneg _
  refine ⟨8 * (d + 1) * (c * (cost d 1 * (C * (2 * (C * cost d m * smallRankCostConstant d))))), by positivity, fun J =>
    ⟨8 * (d + 1) * (c * stepCostConstant d m C ^ 3 * ∑ i ∈ range (J * smallRankExponent d + 1), stepCostConstant d m C ^ i), by positivity, ?_⟩⟩
  intro P _ X Y H h q Z t κ B ε ω ρ E big am am' pos dom inner edge fine slim faint
  obtain ⟨σ, f⟩ : ∃ σ : Stability (Y.Cx H), IsSharp (Y.all.rich H) ((m : ℝ) • h) C z σ := sharp ⟨Y.all.rich H, ⟨Y.Cᵐᵒᵖ⟩⟩ _ (am.smul (by linarith only [one, coarse]))
  obtain ⟨x, x0, wide⟩ := ((eventually_gt_atTop 0).and (am'.eventually ((4 * (d + 1) : ℝ) • (m : ℝ) • h))).exists
  have short := isShort_of fine.regular am'
  have b := short.between (fun _ z => (f.of_no_pos fun g _ => z g).mono (by norm_num)) fun _ z => (f.of_no_neg fun g _ => z g).mono (by norm_num)
  have few : J * factors d ≤ J * smallRankExponent d := Nat.mul_le_mul_left _ (smallRankExponent_def d ▸ Nat.le_mul_of_pos_right _ (by omega))
  have rank := faint.rank_le (τ := σ) (c := C * cost d m) short am ((dom_smul am.nef dom (J * factors d).cast_nonneg (by norm_cast; omega)).congr rfl
    (by rw [pow_g, Tests.Cox.form_g]; module)) (by positivity)
    fun F => by grw [f.mass_le, size_le am.nef (.refl f.ample.nef), mul_assoc]
  rw [← pow_mul] at rank
  have B0 := inner.nonneg.1
  have each (n) (l : n < 8 * (d + 1)) := abs_le_slice f am.nef coarse (pass n (mem_range.2 l) big am f x⁻¹ (by positivity)) pos dom edge c0 inner
    (.eventuallyRemovesDefect_of_neat (h := q) (isDefect_field (.zero (zero_mem _))) (f.ample.smul (inv_pos.2 x0)).nef
      (fun a e => (fine.isNearlyRegularComplex_of_isFine (v := 0) nofun (.zero (by simp)) e).imp_right fun k => forall_eq.2 (k _ (.inl rfl)))
      ((wide.smul (inv_pos.2 x0).le).congr (inv_smul_smul₀ x0.ne' q) (smul_comm ..)).2) slim
  have key := Finset.abs_sum_le_sum_abs (fun n => value t (σ.lo (((n + 1 : ℕ) - 4 * (d + 1) : ℤ) * (π / 4)) E) - value t (σ.lo ((n - 4 * (d + 1) : ℤ) * (π / 4)) E)) (range (8 * (d + 1)))
  rw [sum_range_sub fun n : ℕ => value t (σ.lo ((n - 4 * (d + 1) : ℤ) * (π / 4)) E), (additive_value t).iso (b.2.mono (by push_cast; linarith only)).loIso,
    (additive_value t).zero (isZero_lo.2 (b.1.mono (by push_cast; linarith only))), sub_zero] at key
  refine key.trans ((sum_le_card_nsmul _ _ (c * B * (cost d 1 * (C * (2 * (C * cost d m * (smallRankCostConstant d * ρ))))) +
    c * ε * (stepCostConstant d m C ^ 3 * ω) * ∑ i ∈ range (J * smallRankExponent d + 1), stepCostConstant d m C ^ i) fun n l => ?_).trans_eq (by rw [card_range, nsmul_eq_mul]; push_cast; ring))
  rw [show ((n + 1 : ℕ) - 4 * (d + 1) : ℤ) * (π / 4) = (n - 4 * (d + 1) : ℤ) * (π / 4) + π / 4 by push_cast; ring,
    additive_value t (σ.cuts_lo (le_add_of_nonneg_right (by positivity)) E).isExt, add_sub_cancel_left]
  exact (each n (mem_range.1 l)).trans (by grw [rank])

end FormsAsCovers.Summit.Fibres.Polytope
