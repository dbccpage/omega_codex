import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Transport
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.BanachRingSums

open Filter Topology
open scoped Matrix
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase.Main
open LT ConjugationScalar
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C]
  [CompleteSpace C] {B : Boundary p C} {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] [DecidableEq κ]
  (L : Cover B f κ) {d : Type} [Fintype d] [DecidableEq d] {ν : Type} [Fintype ν] [DecidableEq ν]
  {𝔅 : Type} [Ring 𝔅] [Algebra (WittVector p κ) 𝔅] (O : Order p d κ 𝔅) {D : ℕ}

theorem tendsto_root (B : Boundary p C) {x : ℝ} (h : 0 < x) : Tendsto (fun n => x ^ (B.teich n).e) atTop (𝓝 1) := by
  have : Tendsto (fun n => (B.teich n).e) atTop (𝓝 0) :=
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_pow_atTop_atTop_of_one_lt hp.1.one_lt)
  simpa using tendsto_const_nhds.rpow this (.inl h.ne')

theorem spec {m n : ℕ} (R : B.Banach m) (h : m ≤ n) : Spec R.τ (B.teich n) (R.ι n h) :=
  ⟨R.iota_teichmuller n h, fun r => (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (norm_nonneg _)
    (Nat.cast_pos.2 (pow_pos hp.1.pos n))).2 (by rw [Real.rpow_natCast]; exact R.norm_ι n h r)⟩

abbrev dg : List (Letter d κ) → ℕ := deg (·.2.1)

theorem tendsto_degree₂ : Tendsto (dg (d := d) (κ := κ)) cofinite atTop :=
  tendsto_deg fun n => (Set.finite_univ.prod ((Set.finite_Iic n).prod Set.finite_univ)).subset fun _ h => ⟨trivial, h, trivial⟩

theorem matrix_mul_mul_apply (P X Q : Matrix ν ν C) (i j : ν) : (P * X * Q) i j = ∑ e : ν × ν, P i e.1 * Q e.2 j * X e.1 e.2 := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type_right, mul_right_comm _ (Q _ _)]

theorem exists_fifth (x : B.T) : ∃ r : B.T, ‖r‖ = ‖x‖ ^ (0.4 : ℝ) := by
  have := B.algClosed
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (B.sharp x) (by norm_num : 0 < 5)
  choose s hs using fun c : C => IsAlgClosed.exists_pow_nat_eq c hp.1.pos
  obtain ⟨r, hr⟩ := B.sharp_surj (s^[·] c) fun n => by rw [Function.iterate_succ_apply', hs]
  refine ⟨(iterateFrobeniusEquiv B.T p 0).symm r ^ 2, ?_⟩
  rw [norm_pow, ← B.norm_sharp, hr, ← B.norm_sharp, ← hc, norm_pow, ← Real.rpow_natCast_mul (norm_nonneg _)]
  norm_num

variable (ν) in
set_option maxHeartbeats 800000 in
theorem expansion (h7 : 7 ≤ p) : ∀ᶠ h in atTop, ∃ (γ : d → κˣ → 𝔅ˣ) (m : ℕ) (R : B.Banach m) (Λ : ℝ)
    (c : 𝔅ˣ → Idx p d → List (Letter d κ) → R.R) (c' : 𝔅ˣ → List (Letter d κ) → R.R),
    (∀ i a k, (p : 𝔅) ^ h ∣ ↑(γ i a ^ p ^ k) - 1) ∧ 1 ≤ Λ ∧
    (∀ y, ∃ δ : Idx p d → ℝ, Tendsto δ cofinite (𝓝 0) ∧ ∀ α w, ‖c y α w‖ ≤ δ α * Λ ^ dg w) ∧
    (∀ g, ∃ M, ∀ w, ‖c' g w‖ ≤ M * Λ ^ dg w) ∧
    ∀ (U : 𝔅ˣ →* Matrix ν ν C) (G : Letter d κ → Matrix ν ν C) (η : ℝ), (∀ l, 1 + G l = U (γ l.1 l.2.2 ^ p ^ l.2.1)) →
      0 < η → η < 1 → (∀ l, EntriesNormLe₅ (G l) (η ^ (l.2.1 + 1))) →
    ∀ᶠ n in atTop, ∀ (θ : 𝔅ˣ →* C) D (Φ : Mon d D → 𝔅 → Matrix ν ν C), (∀ g, B.tm n (L.E (O.lg g • L.ξ)) = θ g) →
      IsSymbol L O n D (fun g => θ g • U g) Φ → ∃ X,
        (∀ (y : 𝔅ˣ) α, piece L O n Φ h y α = θ y • U y * (val G (fun w => B.ιW n (R.incl (c y α w))) * X)) ∧
        ∀ g, U g * X * U g⁻¹ = val G (fun w => B.ιW n (R.incl (c' g w))) * X := by
  filter_upwards [L.local_phase C ν O h7 (by simpa using exists_fifth (L.c L.ξ)), eventually_ne_atTop 0] with h ⟨γ, ε, α₀, ε0, hγ, H⟩ h0
  have q1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ pR
  obtain ⟨m, hm⟩ := (small_pow (p := p) (by positivity) q1 ε0).exists
  obtain ⟨R⟩ := B.nonempty_banach m
  have nt (x) : ‖R.τ.tm x‖ = ‖x‖ := by rw [R.τ.normTeichmuller₂, R.e_eq, Real.rpow_one]
  obtain ⟨π, π0, π1, π2⟩ : ∃ π : B.T, 0 < ‖π‖ ∧ ‖π‖ ≤ 1 ∧ ‖π‖ ≤ ε := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one ε0 (L.norm_lt L.ξ)
    refine ⟨L.c L.ξ ^ k, ?_⟩
    rw [norm_pow, norm_c]
    exact ⟨pow_pos L.ξ_pos _, pow_le_one₀ (norm_nonneg _) (L.norm_lt _).le, hk.le⟩
  obtain ⟨a, a1, a2⟩ := H R.R R.τ (Ser R.R (Letter d κ)) (fun l x => R.τ.tm (π ^ (l.2.1 + 1)) • shift l x) (lp.single ⊤ [] 1)
    R.e_eq (R.ε_eq ▸ hm.le) fun l x => (LT.nsmul (norm_shift l x)).trans (by rw [nt, norm_pow]; gcongr)
  clear H
  choose b b1 b2 using fun g g' => transport L h7 R.τ (isUnit_operator_matrix O g g') a a1
  have A : L.Adm (fun _ => L.rad 0) 1 (O.b.equivFun 1) := Tri.one.adm₀ h7 _
  choose e _ e2 using fun g => (b1 g g).op C .one A (isMul_Einv_order O)
  let co (x : Ser R.R (Letter d κ)) (w) := R.τ.tm (π⁻¹ ^ dg w) * x w
  have cb (x w) : ‖co x w‖ ≤ ‖x‖ * ‖π‖⁻¹ ^ dg w := by
    rw [mul_comm]; exact norm_mul_le_of_le (by rw [nt]; simp) (le_norm x w)
  refine ⟨γ, m, R, ‖π‖⁻¹, fun y α => co (b y⁻¹ 1 α), fun g => co (e g α₀), hγ, (one_le_inv₀ π0).2 π1,
    fun y => ⟨fun α => ‖b y⁻¹ 1 α‖, ?_, fun _ => cb _⟩, fun g => ⟨_, cb _⟩, fun U G η hG η0 η1 Gb => ?_⟩
  · obtain ⟨ρ, r0, r1, r⟩ := b1 y⁻¹ 1
    simpa [Teich.Conv, mon] using r.mono (ρ' := fun _ => 1) (fun _ => r0) (by simp [r1.le])
  filter_upwards [eventually_ge_atTop m, (tendsto_root B ε0).eventually (le_mem_nhds q1), (tendsto_root B ε0).eventually (le_mem_nhds η1),
    (tendsto_root B π0).eventually (lt_mem_nhds η1)] with n hn n1 n2 n3 θ D Φ hθ hΦ
  have sp := spec R hn
  rw [← (B.teich n).normTeichmuller₂] at n3
  have u0 := η0.trans n3
  let X : Matrix ν ν C := .of fun i j =>
    L.op (B.teich n).tm (fun _ => L.rad 0) (L.aff 1 (O.b.equivFun 1)) (L.InverseExponentialTrace O) (ClassicalVectorOfSymbol L n (cut O Φ h 1 i j)) α₀
  obtain ⟨Ψ, Ψ1, Ψ2, Ψ3⟩ := exists_val (R.ι n hn) (B.teich n).e_pos sp.le tendsto_degree₂
    (G := fun l => ((B.teich n).tm π)⁻¹ ^ (l.2.1 + 1) • G l) (by positivity) ((inv_mul_lt_one₀ u0).2 n3)
    (fun l => by rw [mul_pow]; exact (Gb l).smul (by simp)) X
  replace Ψ1 (i j x) : Ψ i j x = (val G (fun w => B.ιW n (R.incl (co x w))) * X) i j := by
    rw [Ψ1, val_smul]
    simp only [← R.ι_eq n hn]
    simp only [co, map_mul, map_pow, sp.tm, map_inv₀]
  have an := analytic_cut_of_isSymbol hΦ h 1
  have cv (i j) := (TV_conv_and_decay h7 (an i j) 0 (by simp) (ρ := L.rad 0) (by
    rw [pow_zero, one_smul]; nlinarith [(L.rad_zero_bounds h7).1, (L.rad_zero_bounds h7).2, norm_nonneg (L.rad 0)]) (L.rad_zero_bounds h7).2).1
  have key (j) := a2 (B.teich n) _ (Ψ · j) G (fun i => ClassicalVectorOfSymbol L n (cut O Φ h 1 i j)) sp n1
    (fun l => (Gb l).mono (pow_le_pow_left₀ η0.le n2 _))
    (fun l i x => by
      rw [map_smulₛₗ, Ψ3, sp.tm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_pow, Matrix.smul_apply, smul_mul_assoc, inv_pow, smul_inv_smul₀ (pow_ne_zero _ (norm_pos_iff.1 u0))])
    (cv · j)
    (fun i ρ r1 r2 => by
      rw [op_TV_eq_TV_pull h7 (an i j) .one isUnit_one]
      refine TV_conv_and_decay h7 ((an i j).pull _ _) h (fun x hx => ?_) r1 r2
      rw [← dvd_symm O]
      contrapose! hx
      have : cut O Φ h 1 i j (x + O.b.equivFun 1) = 0 := funext fun k => if_neg (by
        rwa [map_add, LinearEquiv.symm_apply_apply, add_sub_cancel_right])
      rw [pull, Matrix.one_mulVec, this, Matrix.mulVec_zero])
    (fun l i => by
      have := hγ l.1 l.2.2 l.2.1
      rw [op_TV_eq_TV_pull h7 (an i j) (.of_dvd fun i j => (dvd_pow_self _ h0).trans (mat_dvd O this i j)) (isUnit_operator_matrix O _ _),
        pull_cut h7 hΦ _ 1 1 (by simpa using this), hG, show (B.teich n).tm = B.tm n from rfl, hθ]
      simp [Fintype.sum_prod_type, Matrix.one_apply])
    (Ψ2 · j)
  have tr (g g' y hy i j) := (pull_cut h7 hΦ g g' y hy i j).symm.trans (b2 g g' n _ (Ψ i j) D _ sp (an i j) (key j i))
  refine ⟨X, fun y α => ?_, fun g => ?_⟩
  · have : θ y⁻¹ • U y⁻¹ * piece L O n Φ h y α * θ 1⁻¹ • U 1⁻¹ = val G (fun w => B.ιW n (R.incl (co (b y⁻¹ 1 α) w))) * X := by
      ext i j
      rw [matrix_mul_mul_apply, ← Ψ1]
      exact congrFun (tr y⁻¹ 1 y (by simp) i j) α
    beta_reduce
    rw [← this, ← mul_assoc, ← mul_assoc, smul_mul_smul_comm, ← map_mul, ← map_mul, mul_inv_cancel]; simp
  · rw [show U g * X * U g⁻¹ = θ g • U g * X * θ g⁻¹ • U g⁻¹ by
      rw [smul_mul_assoc, smul_mul_smul_comm, ← map_mul θ, mul_inv_cancel, map_one, one_smul]]
    ext i j
    have := congrFun (e2 g _ _ (Ψ i j) sp) α₀
    rw [← tr g g 1 (by simp) i j, op_sum A (isMul_Einv_order O) _ _ fun _ _ => cv _ _, Ψ1] at this
    rw [matrix_mul_mul_apply]; exact this

end
end ArtinSoluble.P.Phase.Main
