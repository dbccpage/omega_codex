import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.EllipticDominantTerm
import Gln.ForMathlib.Compatibility.MemLp

open Filter Topology
open scoped Matrix
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase.LT
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [NormedField T] [CharP T p] [PerfectRing T p] [IsUltrametricDist T]
  {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : LT p T f κ} {d : Type} [Fintype d] [DecidableEq d]
  {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] {τ : Teich p T R}
  [DecidableEq κ] [CompleteSpace R] {C : Type} [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
  {𝔼 : Type} [NormedAddCommGroup 𝔼] [Module R 𝔼] [IsBoundedSMul R 𝔼] [CompleteSpace 𝔼] [IsUltrametricDist 𝔼]
  {ν : Type} [Fintype ν]

theorem nsmul {r : R} {x : 𝔼} {M : ℝ} (h : ‖x‖ ≤ M) : ‖r • x‖ ≤ ‖r‖ * M := (norm_smul_le _ _).trans (by gcongr)

variable (C ν) in
theorem neumann {ι A : Type} [Fintype A] {ω : ι → ℝ} (ω0 : ∀ α, 0 < ω α) {θ M : ℝ} (θ0 : 0 < θ) (θ1 : θ < 1) (M0 : 0 ≤ M)
    (K : ι → ι → R) (c : ι → A → R) (nx : ι → ι) (s : ι → A → ℝ) (S : ι → A → 𝔼 → 𝔼) (b : ι → 𝔼) (s0 : ∀ α a, 0 ≤ s α a)
    (hK : ∀ α β, ‖K α β‖ * ω β ≤ θ * ω α) (hN : ∀ α, Tendsto (fun β => ‖K α β‖ * ω β) cofinite (𝓝 0))
    (hc : ∀ α a, ‖c α a‖ * ω (nx α) * s α a ≤ θ * ω α) (hS : ∀ α a x, ‖S α a x‖ ≤ s α a * ‖x‖) (hb : ∀ α, ‖b α‖ ≤ M * ω α) :
    ∃ x : ι → 𝔼, (∀ α, ‖x α‖ ≤ M * ω α) ∧ ∀ (φ : R →+* C) (e M' : ℝ) (Ψ : ν → 𝔼 →SL[φ] C) (G : ι → A → ν → ν → C) (t : ν → ι → C),
      0 < e → (∀ r, ‖φ r‖ ≤ ‖r‖ ^ e) → (∀ α a i j, ‖G α a i j‖ ≤ s α a ^ e) →
      (∀ α a i x, Ψ i (S α a x) = ∑ j, G α a i j * Ψ j x) → (∀ i α, ‖t i α‖ ≤ M' * ω α ^ e) →
      (∀ i α, HasSum (fun β => φ (K α β) * t i β) (t i α - Ψ i (b α) - ∑ a, φ (c α a) * ∑ j, G α a i j * t j (nx α))) →
      ∀ i α, t i α = Ψ i (x α) := by
  obtain ⟨y, y0, y1⟩ : ∃ y : ℕ → ι → 𝔼, y 0 = b ∧ ∀ n α, y (n + 1) α = ∑' β, K α β • y n β + ∑ a, c α a • S α a (y n (nx α)) :=
    ⟨Nat.rec b fun _ y α => ∑' β, K α β • y β + ∑ a, c α a • S α a (y (nx α)), rfl, fun _ _ => rfl⟩
  have yb (n α) : ‖y n α‖ ≤ M * θ ^ n * ω α := by
    induction n generalizing α with
    | zero => simpa [y0] using hb α
    | succ n ih =>
      have := ω0 α
      have m0 : 0 ≤ M * θ ^ n := by positivity
      rw [y1, pow_succ]
      refine norm_add_le_of_le_ultrametric₄ (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun β => (nsmul (ih β)).trans ?_)
        (norm_sum_le_of_le_ultrametric (by positivity) fun a _ => (nsmul ((hS _ _ _).trans (mul_le_mul_of_nonneg_left (ih _) (s0 _ _)))).trans ?_)
      · linarith [mul_le_mul_of_nonneg_left (hK α β) m0]
      · linarith [mul_le_mul_of_nonneg_left (hc α a) m0]
  have su (α) : Summable (y · α) := .of_norm_bounded (((summable_geometric_of_lt_one θ0.le θ1).mul_left M).mul_right _) (yb · α)
  refine ⟨fun α => ∑' n, y n α, fun α => IsUltrametricDist.norm_tsum_le_of_forall_le fun n => (yb n α).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right M0 (pow_le_one₀ θ0.le θ1.le)) (ω0 α).le), ?_⟩
  intro φ e M' Ψ G t e0 hφ hG hΨ ht H i α
  have M0' : 0 ≤ M' := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (ht i α)) (Real.rpow_pos_of_pos (ω0 α) _)
  let r (N i α) := t i α - ∑ n ∈ .range N, Ψ i (y n α)
  have r1 (N i α) : r (N + 1) i α = r N i α - Ψ i (y N α) := by simp only [r, Finset.sum_range_succ]; ring
  have rel (N i α) : HasSum (fun β => φ (K α β) * r N i β) (r (N + 1) i α - ∑ a, φ (c α a) * ∑ j, G α a i j * r N j (nx α)) := by
    induction N with
    | zero => simpa [r, y0] using H i α
    | succ N ih =>
      have : Summable fun β => K α β • y N β := summable_of_le (by simpa using (hN α).const_mul (M * θ ^ N))
        (b := fun β => M * θ ^ N * (‖K α β‖ * ω β)) fun β => (nsmul (yb N β)).trans_eq (by ring)
      have := ih.sub ((Ψ i).hasSum this.hasSum)
      simp only [r1, y1, map_add, map_sum, map_smulₛₗ, smul_eq_mul, hΨ, mul_sub, Finset.sum_sub_distrib] at this ⊢
      exact this.summable.hasSum_iff.2 (by rw [this.tsum_eq]; ring)
  have st {u v : C} {a b : ℝ} (a0 : 0 ≤ a) (h : ‖u‖ ≤ a ^ e) (b0 : 0 ≤ b) (k : ‖v‖ ≤ M' * b ^ e) : ‖u * v‖ ≤ M' * (a * b) ^ e :=
    (norm_mul_le_of_le h k).trans_eq (by rw [Real.mul_rpow a0 b0]; ring)
  have rb (N i α) : ‖r N i α‖ ≤ M' * (θ ^ N * ω α) ^ e := by
    induction N generalizing i α with
    | zero => simpa [r] using ht i α
    | succ N ih =>
      have := ω0 α
      rw [← add_eq_of_eq_sub (rel N i α).tsum_eq, pow_succ]
      refine norm_add_le_of_le_ultrametric₄ (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun β => ?_) (norm_sum_le_of_le_ultrametric (by positivity) fun a _ => ?_)
      · have := ω0 β
        refine (st (norm_nonneg _) (hφ _) (by positivity) (ih i β)).trans ?_
        gcongr _ * ?_ ^ _
        linarith [mul_le_mul_of_nonneg_left (hK α β) (pow_pos θ0 N).le]
      · have := ω0 (nx α)
        have := s0 α a
        refine (st (norm_nonneg _) (hφ _) (by positivity) (norm_sum_le_of_le_ultrametric (by positivity) fun j _ => st this (hG α a i j) (by positivity) (ih j _))).trans ?_
        gcongr _ * ?_ ^ _
        linarith [mul_le_mul_of_nonneg_left (hc α a) (pow_pos θ0 N).le]
  refine sub_eq_zero.1 (tendsto_nhds_unique (((Ψ i).hasSum (su α).hasSum).tendsto_sum_nat.const_sub (t i α)) (squeeze_zero_norm (rb · i α) ?_))
  simpa [e0.ne'] using (((tendsto_pow_atTop_nhds_zero_of_lt_one θ0.le θ1).mul_const (ω α)).rpow_const (.inr e0.le)).const_mul M'

variable (τ) in
structure Spec (τ' : Teich p T C) (φ : R →+* C) : Prop where
  tm : ∀ x, φ (τ.tm x) = τ'.tm x
  le : ∀ r, ‖φ r‖ ≤ ‖r‖ ^ τ'.e

theorem cont_of_le {V : Type} [NormedAddCommGroup V] (φ : V →+ C) {e M : ℝ} (e0 : 0 < e) (h : ∀ x, ‖φ x‖ ≤ M * ‖x‖ ^ e) : Continuous φ := by
  refine continuous_of_continuousAt_zero φ ?_
  rw [ContinuousAt, map_zero]
  exact squeeze_zero_norm h (by simpa [e0.ne'] using ((tendsto_norm_zero (E := V)).rpow_const (.inr e0.le)).const_mul M)

theorem Spec.ker {τ' : Teich p T C} {φ} (s : Spec τ τ' φ) {ρ : d → T} {g b m} (h : L.Adm ρ g b) (hm : L.IsMul m) (α β : Idx p d) :
    φ (L.ker τ.tm ρ (L.aff g b) m α β) = L.ker τ'.tm ρ (L.aff g b) m α β := by
  rw [ker_map h hm φ (cont_of_le φ.toAddMonoidHom (M := 1) τ'.e_pos (by simpa using s.le))]; simp only [s.tm]

theorem weight_null (w : Weight p f d) {ρ ρ' : T} (h0 : ρ ≠ 0) (h : ‖ρ‖ < ‖ρ'‖) :
    Tendsto (fun β : Idx p d => w.W β * ‖mon (fun _ => ρ) β.1‖ * ‖mon (fun _ => ρ') (-β.1)‖) cofinite (𝓝 0) := by
  have r0 := norm_pos_iff.2 h0
  have c0 := div_pos r0 (r0.trans h)
  have c1 := (div_lt_one (r0.trans h)).2 h
  simp only [mon_neg, norm_inv, mul_assoc, ← div_eq_mul_inv, mul_div_assoc, norm_mon, ← Finset.prod_div_distrib,
    ← Real.div_rpow r0.le (norm_nonneg ρ')]
  generalize ‖ρ‖ / ‖ρ'‖ = c at *
  refine (null_iff fun β => by have := w.pos β; positivity).2 fun δ hδ => ?_
  choose n hn using w.small δ hδ
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ c1
  refine ((Set.Finite.pi' fun i => (Set.finite_Icc (0 : ℤ) (m * p ^ n i)).image fun k : ℤ => (k : IntAwayPrime p) * ppow p (-n i)).preimage
    Subtype.val_injective.injOn).subset fun β hβ i => ?_
  have hβ : δ < _ := not_le.1 hβ
  have b0 (i) : (0 : ℚ) ≤ β.1 i := (β.2 i).le
  have l (s : Finset d) : ∏ i ∈ s, c ^ ((β.1 i : ℚ) : ℝ) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => by positivity) fun i _ => Real.rpow_le_one c0.le c1.le (Rat.cast_nonneg.2 (b0 i))
  obtain ⟨k, hk⟩ := lev_le.1 (hn i β (hβ.le.trans (mul_le_of_le_one_right (w.pos β).le (l _))))
  have := (hm.trans hβ).le.trans (mul_le_of_le_one_left (by positivity) (w.le β))
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at this
  have := this.trans (mul_le_of_le_one_right (by positivity) (l _))
  rw [← Real.rpow_natCast, Real.rpow_le_rpow_left_iff_of_base_lt_one c0 c1, Rat.cast_le_natCast] at this
  have := b0 i
  refine ⟨k, ⟨?_, ?_⟩, Subtype.ext (by simp [← hk, hp.1.ne_zero])⟩
  · qify; rw [← hk]; positivity
  · qify; rw [← hk]; gcongr

theorem weight_decay (hf : 2 ≤ f) (w : Weight p f d) {τ' : Teich p T C} (hε : τ'.ε ≤ w.ε ^ τ'.e) {ρ : d → T} (h0 : ∀ i, ρ i ≠ 0)
    {t : Idx p d → C} (ht : τ'.Conv ρ t) (hd : τ'.Decay f ρ t) : ∀ᶠ M in atTop, ∀ β, ‖t β‖ ≤ M * (w.W β * ‖mon ρ β.1‖) ^ τ'.e := by
  obtain ⟨M, h⟩ := hd
  obtain ⟨A, hA⟩ := Tendsto.bddAbove_range_of_cofinite ht
  obtain ⟨c, c0, hc⟩ := w.large
  have := τ'.ε_pos
  have := τ'.e_pos
  have := w.ε_pos
  filter_upwards [eventually_ge_atTop (max A (M / τ'.ε) / c ^ τ'.e), eventually_ge_atTop 0] with N hN N0 β
  obtain ⟨j, j1, j2⟩ : ∃ j, (∀ i, lev (β.1 i) ≤ f * j) ∧ ‖t β‖ * ‖τ'.tm (mon ρ (-β.1))‖ ≤ max A (M / τ'.ε) * τ'.ε ^ j := by
    obtain ⟨k, hk⟩ := Finite.exists_le fun i => lev (β.1 i)
    replace hk (i) : lev (β.1 i) ≤ f * k := by nlinarith [hk i]
    induction k with
    | zero => exact ⟨0, hk, (hA ⟨β, rfl⟩).trans (by simp)⟩
    | succ k ih =>
      by_cases c : ∀ i, lev (β.1 i) ≤ f * k
      · exact ih c
      refine ⟨_, hk, (h k β (by simpa only [lev_le] using c)).trans ?_⟩
      rw [show M * τ'.ε ^ k = M / τ'.ε * τ'.ε ^ (k + 1) by field_simp; ring]; gcongr; simp
  rw [mon_neg, τ'.norm_inv, mul_inv_le_iff₀ (τ'.pos (mon_ne h0 _)), τ'.normTeichmuller₂] at j2
  rw [div_le_iff₀ (by positivity)] at hN
  have := hc j β j1
  calc _ ≤ _ := j2
    _ ≤ N * c ^ τ'.e * (w.ε ^ τ'.e) ^ j * ‖mon ρ β.1‖ ^ τ'.e := by gcongr
    _ = N * (c * w.ε ^ j * ‖mon ρ β.1‖) ^ τ'.e := by
      rw [Real.mul_rpow, Real.mul_rpow, Real.rpow_pow_comm] <;> first | positivity | ring
    _ ≤ _ := by gcongr

variable (τ) in
def IsConvergentPrincipalPart (a : Idx p d → 𝔼) : Prop := ∃ ρ : T, ρ ≠ 0 ∧ ‖ρ‖ < 1 ∧ τ.Conv (fun _ => ρ) a

variable (C ν) in
theorem rigid {dd : d → WittVector p κ} {h : ℕ} (M : L.Moves dd h) (h0 : h ≠ 0) {ρ : T}
    (hρ : ‖ρ‖ = (‖L.ξ‖ ^ (0.4 : ℝ)) ^ p ^ (f * h)) (τe : τ.e = 1) (w : Weight p f d)
    (hw : w.Elliptic (fun β => ‖τ.tm (mon (fun _ => ρ) β.1)‖) fun l => L.ker τ.tm (fun _ => ρ) (L.aff (M.g l) (M.b l)) (M.m l))
    (S : Letter d κ → 𝔼 → 𝔼) (hS : ∀ l x, ‖S l x‖ ≤ w.ε ^ (l.2.1 + 1) * ‖x‖) (e₀ : 𝔼) :
    ∃ a : Idx p d → 𝔼, IsConvergentPrincipalPart τ a ∧ ∀ (τ' : Teich p T C) (φ : R →+* C) (Ψ : ν → 𝔼 →SL[φ] C) (G : Letter d κ → ν → ν → C)
      (t : ν → Idx p d → C), Spec τ τ' φ → τ'.ε ≤ w.ε ^ τ'.e → (∀ l i j, ‖G l i j‖ ≤ (w.ε ^ τ'.e) ^ (l.2.1 + 1)) →
      (∀ l i x, Ψ i (S l x) = ∑ j, G l i j * Ψ j x) → (∀ i, τ'.Conv (fun _ => ρ) (t i) ∧ τ'.Decay f (fun _ => ρ) (t i)) →
      (∀ l i α, L.op τ'.tm (fun _ => ρ) (L.aff (M.g l) (M.b l)) (M.m l) (t i) α = t i α + ∑ j, G l i j * t j α) →
      (∀ i, Ψ i e₀ = t i w.α₀) → ∀ i α, t i α = Ψ i (a α) := by
  have nt (x) : ‖τ.tm x‖ = ‖x‖ := by rw [τ.normTeichmuller₂, τe, Real.rpow_one]
  have ρ0 : ρ ≠ 0 := norm_pos_iff.1 (lt_of_le_of_lt (by positivity) (ball_rad hρ).1)
  obtain ⟨ρ', r1, r2⟩ := L.exists_near (norm_nonneg _) (ball_rad hρ).2
  have ρ0' : ρ' ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt r1)
  rcases isEmpty_or_nonempty d with _ | _
  · exact ⟨fun _ => e₀, ⟨ρ', ρ0', r2, by simp [Teich.Conv]⟩, fun _ _ _ _ t _ _ _ _ _ _ H i α => by rw [H, Subsingleton.elim α w.α₀]⟩
  have A := M.adm hρ h0
  have A' (l) : L.Adm (fun _ => ρ') (M.g l) (M.b l) :=
    .of_dvd r2 (fun i => ((A l).cen i).trans r1) fun i j => (dvd_pow_self _ (by omega)).trans (M.hg l i j)
  choose! l nx c h1 h2 using hw
  simp only [nt] at h1 h2
  let ω (β : Idx p d) := w.W β * ‖mon (fun _ => ρ) β.1‖
  have ω0 (β) : 0 < ω β := mul_pos (w.pos β) (norm_pos_iff.2 (mon_ne (fun _ => ρ0) _))
  have nul (K : ℝ) : Tendsto (fun β : Idx p d => K * (ω β * ‖mon (fun _ => ρ') (-β.1)‖)) cofinite (𝓝 0) := by
    simpa using (weight_null w ρ0 r1).const_mul K
  have ε0 := w.ε_pos
  obtain ⟨x, x1, x2⟩ := neumann C ν ω0 w.θ_pos w.θ_lt (div_nonneg (norm_nonneg e₀) (ω0 w.α₀).le)
    (fun α β => if α = w.α₀ then 0 else (if α = β then 1 else 0) - ∑ a, c α a *
      (L.ker τ.tm (fun _ => ρ) (L.aff (M.g (l α a)) (M.b (l α a))) (M.m (l α a)) (nx α) β - if nx α = β then 1 else 0))
    (fun α a => if α = w.α₀ then 0 else c α a) nx (fun α a => w.ε ^ ((l α a).2.1 + 1)) (fun α a => S (l α a))
    (fun α => if α = w.α₀ then e₀ else 0) (fun _ _ => by positivity)
    (fun α β => by
      by_cases e : α = w.α₀
      · simpa only [if_pos e, norm_zero, zero_mul] using (mul_pos w.θ_pos (ω0 α)).le
      · simp only [if_neg e, ω]; rw [norm_sub_rev]; linarith [h2 α e β])
    (fun α => by
      by_cases e : α = w.α₀
      · simpa [e] using tendsto_const_nhds
      refine squeeze_zero' (.of_forall fun β => mul_nonneg (norm_nonneg _) (ω0 β).le) ?_ (nul ((∑ a, ‖c α a‖) * ‖mon (fun _ => ρ') (nx α).1‖))
      filter_upwards [eventually_cofinite_ne α, eventually_cofinite_ne (nx α)] with β b1 b2
      simp only [if_neg e, if_neg b1.symm, if_neg b2.symm, sub_zero, zero_sub, norm_neg, ker_indep (A _) (M.isMul _) (A' _)]
      refine (mul_le_mul_of_nonneg_right (norm_sum_le_of_le _ fun a _ => norm_mul_le_of_le le_rfl
        (ker_le (A' _) (M.isMul _) _ _)) (ω0 β).le).trans_eq ?_
      rw [← Finset.sum_mul, nt, nt]; ring)
    (fun α a => by
      split_ifs with e
      · simpa using (mul_pos w.θ_pos (ω0 α)).le
      · refine le_trans ?_ ((h1 α e a).trans_eq (mul_assoc _ _ _))
        gcongr; exact mul_le_of_le_one_left (norm_nonneg _) (w.le _))
    (fun _ _ => hS _)
    (fun α => by
      have := ω0 α
      have := ω0 w.α₀
      split_ifs with e
      · rw [e, div_mul_cancel₀ _ this.ne']
      · rw [norm_zero]; positivity)
  refine ⟨x, ⟨ρ', ρ0', r2, squeeze_zero (fun _ => by positivity) (fun β => ?_) (nul (‖e₀‖ / ω w.α₀))⟩, ?_⟩
  · rw [nt, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (x1 β) (norm_nonneg _)
  intro τ' φ Ψ G t sp hε hG hΨ ht eig H
  obtain ⟨N, hN⟩ := (eventually_all.2 fun i => weight_decay L.two_le w hε (fun _ => ρ0) (ht i).1 (ht i).2).exists
  refine x2 φ τ'.e N Ψ (fun α a => G (l α a)) t τ'.e_pos sp.le (fun α a i j => (hG _ i j).trans_eq (Real.rpow_pow_comm ε0.le _ _))
    (fun _ _ => hΨ _) hN fun i α => ?_
  by_cases e : α = w.α₀
  · simp [e, H]
  have δ (α : Idx p d) : HasSum (fun β => φ (if α = β then 1 else 0) * t i β) (t i α) := by
    simpa using hasSum_single (f := fun β => φ (if α = β then 1 else 0) * t i β) α fun β h => by simp [h.symm]
  have := (δ α).sub (hasSum_sum (s := .univ) fun a _ => ((hasSum_op (A (l α a)) (M.isMul (l α a)) (ht i).1 (nx α)).sub (δ (nx α))).mul_left (φ (c α a)))
  simpa only [if_neg e, eig, add_sub_cancel_left, map_zero, sub_zero, map_sub, map_sum, map_mul, sp.ker (A _) (M.isMul _), sub_mul,
    Finset.sum_mul, mul_assoc] using this

def Tri (S : Finset d) (g : Matrix d d (WittVector p κ)) : Prop :=
  (∀ i, IsUnit (g i i)) ∧ ∀ i j, j ≠ i → (i ∉ S ∧ j ∈ S) ∨ (p : WittVector p κ) ∣ g i j

theorem Tri.adm {S : Finset d} {g : Matrix d d (WittVector p κ)} (h : Tri S g) (b) {t : T} (h1 : ‖L.ξ‖ < ‖t‖ ^ 2) (h2 : ‖t‖ < 1) :
    L.Adm (fun i => t ^ (if i ∈ S then 2 else 1)) g b := by
  have t0 : 0 < ‖t‖ := by nlinarith [L.ξ_pos, norm_nonneg t]
  have : 2 < p ^ f := L.two_le.trans_lt (Nat.lt_pow_self hp.1.one_lt)
  refine ⟨fun i => ?_, fun i => ?_, h.1, fun i j e => (h.2 i j e).imp (fun k => ?_) fun k => ⟨k, ?_⟩⟩ <;> simp only [norm_pow, ← pow_mul]
  · exact pow_lt_one₀ t0.le h2 (by split_ifs <;> omega)
  · exact ((L.norm_smul _ _).trans_lt h1).trans_le (pow_le_pow_of_le_one t0.le h2.le (by split_ifs <;> omega))
  · exact pow_lt_pow_right_of_lt_one₀ t0 h2 (by simp [k])
  · exact pow_lt_pow_right_of_lt_one₀ t0 h2 (by split_ifs <;> omega)

variable (C) in
theorem IsConvergentPrincipalPart.op {a : Idx p d → 𝔼} (ha : IsConvergentPrincipalPart τ a) {S : Finset d} {g b m} (hg : Tri S g) {ρ₀ : d → T} (A₀ : L.Adm ρ₀ g b) (hm : L.IsMul m) :
    ∃ a' : Idx p d → 𝔼, IsConvergentPrincipalPart τ a' ∧ ∀ (τ' : Teich p T C) (φ : R →+* C) (Ψ : 𝔼 →SL[φ] C), Spec τ τ' φ →
      L.op τ'.tm ρ₀ (L.aff g b) m (fun β => Ψ (a β)) = fun α => Ψ (a' α) := by
  obtain ⟨r, r0, r1, ha⟩ := ha
  obtain ⟨t, t1, t2⟩ := L.exists_near (Real.sqrt_nonneg (max ‖L.ξ‖ ‖r‖)) ((Real.sqrt_lt' one_pos).2 (by simp [r1, L.norm_lt]))
  have t0 := (Real.sqrt_nonneg _).trans_lt t1
  rw [Real.sqrt_lt' t0, max_lt_iff] at t1
  obtain ⟨ρ, A, b1, b2⟩ : ∃ ρ : d → T, L.Adm ρ g b ∧ (∀ i, ‖r‖ ≤ ‖ρ i‖) ∧ ∀ i, ‖ρ i‖ ≤ ‖t‖ :=
    ⟨_, hg.adm b t1.1 t2, fun i => by rw [norm_pow]; exact t1.2.le.trans (pow_le_pow_of_le_one t0.le t2.le (by split_ifs <;> omega)),
      fun i => by rw [norm_pow]; exact pow_le_of_le_one t0.le t2.le (by split_ifs <;> omega)⟩
  replace ha := ha.mono (fun _ => r0) b1
  have le (α β) : ‖L.ker τ.tm ρ (L.aff g b) m α β • a β‖ ≤ ‖τ.tm (mon ρ α.1)‖ * (‖a β‖ * ‖τ.tm (mon ρ (-β.1))‖) :=
    (norm_smul_le _ _).trans ((mul_le_mul_of_nonneg_right (ker_le A hm α β) (norm_nonneg _)).trans_eq (by ring))
  refine ⟨fun α => ∑' β, L.ker τ.tm ρ (L.aff g b) m α β • a β, ⟨t, norm_pos_iff.1 t0, t2, .mono ?_ A.rad.1 b2⟩, fun τ' φ Ψ sp => ?_⟩
  · refine (null_iff fun _ => by positivity).2 fun δ hδ => ?_
    filter_upwards [(eventually_cofinite.1 (Tendsto.eventually ha (ge_mem_nhds hδ))).eventually_all.2 fun β _ =>
      (Tendsto.mul_const ‖a β‖ (principalPart_converges A.rad (isLaurentAnalyticOn_kernel (τ := τ) A hm (-β.1)))).eventually (ge_mem_nhds (show 0 * ‖a β‖ < δ by simpa))] with α H
    have a0 := τ.pos (mon_ne A.rad.1 α.1)
    rw [mon_neg, τ.norm_inv, mul_inv_le_iff₀' a0]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun β => ?_
    by_cases c : ‖a β‖ * ‖τ.tm (mon ρ (-β.1))‖ ≤ δ
    · exact (le α β).trans (by gcongr)
    have := H β c
    rw [mul_right_comm, mon_neg, τ.norm_inv, mul_inv_le_iff₀' a0] at this
    exact (norm_smul_le _ _).trans this
  ext α
  rw [op_indep A₀ hm A, Ψ.map_tsum (summable_of_le (by simpa using Tendsto.const_mul ‖τ.tm (mon ρ α.1)‖ ha) (le α))]
  simp only [LT.op, map_smulₛₗ, sp.ker A hm, smul_eq_mul]

end
end ArtinSoluble.P.Phase.LT
