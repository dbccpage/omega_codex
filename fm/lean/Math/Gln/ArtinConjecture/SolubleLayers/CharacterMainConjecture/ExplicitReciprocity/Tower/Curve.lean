import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.TiltedDisc
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Defs
noncomputable section
namespace ArtinSoluble.C.Rec.Tower₄
open Filter Topology
open P.Phase hiding ppow mon norm_emb none ppow_pos coe_ppow
open P.Honda (Mixed pow_tendsto exists_lim_pow shift_mono q_ne)
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {ι κ X Y : Type} [Fintype ι] [Fintype κ] {D : Disc p ι X} {E : Disc p κ Y} {ρ ε : ℝ}
  (U : Unif p K) {G : Cover p K κ} {b : K} {y : TiltCp p} {t : X → TiltCp p}

theorem null {β r c Q : ℝ} (b0 : 0 < β) (b1 : β < 1) (r0 : 0 ≤ r) (r1 : r < 1) (hc : 0 < c) (hQ : 1 < Q) :
    Tendsto (fun i : ℤ => β ^ (-i) * r ^ (c * Q ^ i)) cofinite (𝓝 0) := by
  have Q0 := one_pos.trans hQ
  obtain rfl | r0 := r0.eq_or_lt
  · exact tendsto_const_nhds.congr fun i => by rw [Real.zero_rpow (by positivity), mul_zero]
  rw [Int.cofinite_eq, tendsto_sup]
  constructor
  · refine squeeze_zero (fun _ => by positivity) (fun i => mul_le_of_le_one_right (by positivity) (Real.rpow_le_one r0.le r1.le (by positivity))) ?_
    exact (((tendsto_rpow_atTop_of_base_lt_one β (by linarith) b1).comp tendsto_intCast_atTop_atTop).comp tendsto_neg_atBot_atTop).congr
      fun i => Real.rpow_intCast _ _
  · have l := Real.log_pos hQ
    refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-β.log / Q.log) (c * -r.log) (mul_pos hc (neg_pos.2 (Real.log_neg r0 r1)))).comp
      (Real.tendsto_exp_atTop.comp (tendsto_intCast_atTop_atTop.const_mul_atTop l))).congr fun i => ?_
    simp only [Function.comp, ← Real.rpow_intCast, Real.rpow_def_of_pos, b0, r0, Q0, ← Real.exp_mul]
    congr 2 <;> push_cast <;> field_simp

def term (b : K) (τ : Emb p K) (y : TiltCp p) (i : ℤ) : ℂ_[p] := τ b ^ (-i) * sharp (frobeniusZPow p (U.d τ + U.f * i) y)

def lam (b : K) (τ : Emb p K) (y : TiltCp p) : ℂ_[p] := ∑' i, term U b τ y i

theorem one_lt_Q : (1 : ℝ) < p ^ U.f := one_lt_pow₀ pR (LF.f_pos U).ne'

theorem norm_term (b τ y i) : ‖term U b τ y i‖ = ‖b‖ ^ (-i) * ‖y‖ ^ ((p : ℝ) ^ U.d τ * (p ^ U.f) ^ i) := by
  rw [term, norm_mul, norm_zpow, LF.norm_emb, norm_sharp, norm_frobeniusIterate, zpow_add₀ pR0.ne', zpow_mul]; rfl

theorem hasSum_lam (h0 : b ≠ 0) (h1 : ‖b‖ < 1) (τ) (hy : ‖y‖ < 1) : HasSum (term U b τ y) (lam U b τ y) := by
  refine (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (tendsto_zero_iff_norm_tendsto_zero.2 ?_)).hasSum
  simp only [norm_term]
  exact null (norm_pos_iff.2 h0) h1 (norm_nonneg _) hy (pow_pos pR0 _) (one_lt_Q U)

@[simp] theorem lam_zero (τ) : lam U b τ 0 = 0 := by simp [lam, term]

theorem lam_mem (h0 : b ≠ 0) (h1 : ‖b‖ < 1) (τ) (ht : Hol K D t) (hl : ∀ x, ‖t x‖ < 1) : (fun x => lam U b τ (t x)) ∈ D.holIn (CompletedUnramifiedField p K) := by
  refine Disc.Approx.mem fun ρ hρ ε hε => ?_
  obtain ⟨r, r0, r1, hr⟩ := ht.bound hl hρ
  have hs := eventually_cofinite.1 ((null (norm_pos_iff.2 h0) h1 r0.le r1 (pow_pos (pR0 (p := p)) (U.d τ)) (one_lt_Q U)).eventually_le_const hε)
  refine ⟨∑ i ∈ hs.toFinset, fun x => term U b τ (t x) i, Subring.sum_mem _ fun i _ =>
    Subring.mul_mem _ (Disc.const_mem (map_zpow₀ τ b (-i) ▸ LF.emb_mem_Wf τ _)) (Disc.holIn_mono inf_le_left (ht _)), fun x hx => ?_⟩
  rw [Finset.sum_apply]
  refine Ser.hasSum_norm_le ((Finset.hasSum_iff_compl _).1 (hasSum_lam U h0 h1 τ (hl x))) hε.le fun i =>
    le_trans ?_ (not_not.1 (mt hs.mem_toFinset.2 i.2))
  rw [norm_term]; gcongr; exact hr x hx

theorem lam_frobenius_mul (h0 : b ≠ 0) (τ) (m : ℤ) (y : TiltCp p) : lam U b τ (frobeniusZPow p (U.f * m) y) = τ b ^ m * lam U b τ y := by
  rw [lam, lam, ← tsum_mul_left, ← (Equiv.subRight m).tsum_eq]
  refine tsum_congr fun i => ?_
  simp only [term, Equiv.subRight_apply, ← mul_assoc, frobenius_frobenius, ← zpow_add₀ ((map_ne_zero τ).2 h0)]; ring_nf

theorem eq_of_mem_Fb_of_norm_sharp_sub_lt {x y : TiltCp p} (hx : x ∈ PrimeFieldClosureInTilt p) (hy : y ∈ PrimeFieldClosureInTilt p) (h : ‖sharp x - sharp y‖ < 1) : x = y := by_contra fun e =>
  (((((CongruentModP.self (norm_le_one_of_mem_algClosurePrimeField hx)).sub (.self (norm_le_one_of_mem_algClosurePrimeField hy))).le_iff le_sup_left).2 le_sup_right).trans_lt (max_lt (mixed p).lt h)).ne
    (norm_eq_one_of_mem_Fb (sub_mem hx hy) (sub_ne_zero.2 e))

theorem exists_omega {t : K} (h : t ^ p ^ U.f = t) : ∃ ω ∈ PrimeFieldClosureInTilt p, ∀ (τ : Emb p K) (i : ℤ), sharp (frobeniusZPow p (U.d τ + U.f * i) ω) = τ t := by
  obtain ⟨σ⟩ := LF.nonempty_emb p K
  choose ω h1 h2 h3 using fun τ : Emb p K => exists_teich (u := τ t) (LF.f_pos U) (by rw [← map_pow, h])
  refine ⟨_, frobenius_mem_Fb (h1 σ) (-U.d σ), fun τ i => ?_⟩
  have e : ω σ ^ p ^ U.d τ = ω τ ^ p ^ U.d σ := eq_of_mem_Fb_of_norm_sharp_sub_lt (pow_mem (h1 _) _) (pow_mem (h1 _) _) (by
    simpa only [map_pow, h3] using U.residue σ τ t (LF.norm_digit U h))
  simp only [← frobeniusIterate_natCast] at e h2
  have k : frobeniusZPow p (U.f * i) (ω τ) = ω τ := by
    rw [frobeniusZPow, zpow_mul]; exact (MulAction.stabilizer (TiltCp p ≃+* TiltCp p) (ω τ)).zpow_mem (x := frobeniusZPow p U.f) (h2 τ) i
  replace e := congrArg (frobeniusZPow p (U.f * i - U.d σ)) e
  rw [frobenius_frobenius, frobenius_frobenius, sub_add_cancel, k] at e
  rw [← h3, ← e, frobenius_frobenius]; ring_nf

theorem co_prod (x : X) (y : Y) : co (D.prod E) (x, y) = Sum.elim (co D x) (co E y) := by ext (i | i) <;> rfl
theorem rad_prod_le {x : X} {y : Y} (h : D.rad x ≤ ρ) (k : E.rad y ≤ ρ) : (D.prod E).rad (x, y) ≤ ρ :=
  (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)).2 (Sum.forall.2 ⟨fun i => (Ser.norm_T_le x i).trans h, fun i => (Ser.norm_T_le y i).trans k⟩)

theorem co_zero (G : Cover p K κ) : co G.D 0 = 0 := norm_eq_zero.1 ((rad_eq _).symm.trans G.rad_zero)
@[simp] theorem q_zero (τ) : G.q τ 0 = 0 := by simpa using G.q_add τ 0 0

variable (D G) in
def discToCoverMaps : Submodule K (X → G.X) where
  carrier := {φ | D.IsMor G.D (CompletedUnramifiedIntegers p K) φ}
  zero_mem' := isMor_iff.2 fun _ => by simp only [Pi.zero_apply, co_zero]; exact .const (zero_mem _)
  add_mem' a b := G.add_mor.comp (Disc.IsMor.prod a b)
  smul_mem' a _ h := (G.smul_mor a).comp h

variable (D G) in
def Im (f : Emb p K → X → ℂ_[p]) : Prop := ∃ φ ∈ discToCoverMaps D G, ∀ τ x, G.q τ (φ x) = f τ x

theorem Im.congr {f g} (h : Im D G f) (e : ∀ τ x, f τ x = g τ x) : Im D G g := funext₂ e ▸ h
theorem Im.smul {f} (h : Im D G f) (a : K) : Im D G fun τ x => τ a * f τ x :=
  let ⟨φ, h, e⟩ := h; ⟨a • φ, Submodule.smul_mem _ a h, by simp [G.q_smul, e]⟩
theorem Im.sum {σ : Type} (s : Finset σ) {f : σ → _} (h : ∀ k, Im D G (f k)) : Im D G fun τ x => ∑ k ∈ s, f k τ x := by
  choose φ h e using h
  exact ⟨∑ k ∈ s, φ k, sum_mem fun k _ => h k, fun τ x => by simp only [Finset.sum_apply, ← e]; exact map_sum (AddMonoidHom.mk' _ (G.q_add τ)) _ _⟩

theorem exists_hasSum {σ : Type} (e : ℕ ≃ σ) {φ : σ → X → G.X} (h : ∀ k, φ k ∈ discToCoverMaps D G)
    (h0 : ∀ ρ < 1, ∀ ε > 0, ∀ᶠ k in cofinite, ∀ x, D.rad x ≤ ρ → G.D.rad (φ k x) ≤ ε) :
    ∃ f, Im D G f ∧ ∀ τ x, HasSum (fun k => G.q τ (φ k x)) (f τ x) := by
  let S (n : ℕ) := ∑ k ∈ Finset.range n, φ (e k)
  have hS n : D.IsMor G.D (CompletedUnramifiedIntegers p K) (S n) := (discToCoverMaps D G).sum_mem fun k _ => h _
  have succ n x : S (n + 1) x = S n x + φ (e n) x := by simp [S, Finset.sum_range_succ]
  have key {ρ r ε : ℝ} (hρ : ρ < 1) (hr : r < 1) (r0 : 0 < r) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ x, D.rad x ≤ ρ → ∀ z, (∀ i, ‖co G.D z i‖ ≤ r) →
      ∀ i, ‖co G.D (z + φ (e n) x) i - co G.D z i‖ ≤ ε := by
    obtain ⟨δ, d0, hδ⟩ := mor_uniform G.add_mor hr hε
    rw [← Nat.cofinite_eq_atTop]
    filter_upwards [e.injective.tendsto_cofinite.eventually ((h0 ρ hρ δ d0).and (h0 ρ hρ r r0))] with n hn x hx z hs
    have a i := (co_le _ i).trans (hn.1 x hx)
    have b i := (co_le _ i).trans (hn.2 x hx)
    simpa [rad_eq, pi_norm_le_iff_of_nonneg r0.le, co_prod, co_zero, a, b, hs, r0.le, d0.le] using hδ (z, φ (e n) x) (z, 0)
  obtain ⟨ψ, hψ, l⟩ := exists_limit hS fun ρ hρ ε hε => by
    obtain ⟨r, r0, r1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ n in atTop, ∀ x, D.rad x ≤ ρ → G.D.rad (S n x) ≤ r := by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (key hρ one_half_lt_one one_half_pos one_half_pos)
      obtain ⟨r, r1, hr⟩ := (hS N).rad_le hρ
      obtain ⟨s, s1, hs⟩ := G.add_mor.rad_le (max_lt r1 one_half_lt_one)
      obtain ⟨u, u0, u1, hu⟩ := Ser.exists_rho s1
      refine ⟨u, u0, u1, eventually_atTop.2 ⟨N, fun n hn x hx => ?_⟩⟩
      rw [← add_sub_cancel (S N x) (S n x)]
      refine (hs _ (rad_prod_le (y := S n x - S N x) (le_max_of_le_left (hr x hx)) (le_max_of_le_right ?_))).trans hu
      rw [rad_eq, pi_norm_le_iff_of_nonneg one_half_pos.le]
      induction n, hn using Nat.le_induction with
      | base => simp [co_zero]
      | succ n hn ih => rw [succ, add_sub_right_comm]; exact fun i => nle (hN n hn x hx _ ih i) (ih i)
    filter_upwards [hr, key hρ r1 r0 hε] with n a b x hx using by rw [succ]; exact b x hx _ fun i => (co_le _ i).trans (a x hx)
  refine ⟨_, ⟨ψ, hψ, fun _ _ => rfl⟩, fun τ x => e.hasSum_iff.1 ?_⟩
  have t := tendsto_of_co (Disc.mem_hol (G.q_mem τ)) (l x)
  refine (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_).hasSum_iff_tendsto_nat.2 (t.congr fun n => ?_)
  · simpa [succ, G.q_add, Nat.cofinite_eq_atTop, Function.comp_def] using ((tendsto_add_atTop_iff_nat 1).2 t).sub t
  · simp only [S, Finset.sum_apply]; exact map_sum (AddMonoidHom.mk' _ (G.q_add τ)) _ _

variable (G) in
def HasCurve (g : Emb p K → TiltCp p → ℂ_[p]) : Prop := Im (std p Unit) G fun τ x => g τ (co (std p Unit) x ())

theorem HasCurve.im {g} (h : HasCurve G g) (ht : Hol K D t) (hl : ∀ x, ‖t x‖ < 1) : Im D G fun τ x => g τ (t x) := by
  obtain ⟨γ, hγ, e⟩ := h
  obtain ⟨φ, hφ, c⟩ := exists_mor (std p Unit) (fun _ => ht) fun _ => hl
  exact ⟨γ ∘ φ, Disc.IsMor.comp hγ hφ, fun τ x => by simp only [Function.comp, e, c]⟩

theorem HasCurve.hasSum {g} (h : HasCurve G g) {σ : Type} (e : ℕ ≃ σ) {t : σ → X → TiltCp p} (ht : ∀ k, Hol K D (t k)) (hl : ∀ k x, ‖t k x‖ < 1)
    (h0 : ∀ ρ < 1, ∀ ε > 0, ∀ᶠ k in cofinite, ∀ x, D.rad x ≤ ρ → ‖t k x‖ ≤ ε) : ∃ f, Im D G f ∧ ∀ τ x, HasSum (fun k => g τ (t k x)) (f τ x) := by
  obtain ⟨γ, hγ, q⟩ := h
  choose φ hφ c using fun k => exists_mor (std p Unit) (fun _ => ht k) fun _ => hl k
  simpa only [Function.comp, q, c] using exists_hasSum (D := D) (G := G) e (φ := fun k => γ ∘ φ k) (fun k => Disc.IsMor.comp hγ (hφ k)) fun ρ hρ ε hε => by
    obtain ⟨δ, d0, hδ⟩ := mor_small hγ hε
    exact (h0 ρ hρ δ d0).mono fun k hk x hx => hδ _ (by simpa [rad_eq, c] using hk x hx)

variable (G) in
def Rigid : Prop := ∀ {ι X : Type} [Fintype ι] {D : Disc p ι X}, ∀ φ ∈ discToCoverMaps D G, (∀ τ x, G.q τ (φ x) = 0) → φ = 0

theorem Rigid.ext (h : Rigid G) {φ ψ} (a : φ ∈ discToCoverMaps D G) (b : ψ ∈ discToCoverMaps D G) (e : ∀ τ x, G.q τ (φ x) = G.q τ (ψ x)) (x) : φ x = ψ x :=
  congrFun (sub_eq_zero.1 (h _ (sub_mem a b) fun τ x => (map_sub (AddMonoidHom.mk' _ (G.q_add τ)) _ _).trans (sub_eq_zero.2 (e τ x)))) x
end ArtinSoluble.C.Rec.Tower₄
