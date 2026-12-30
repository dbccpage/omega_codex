import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
open Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys.Site
open Chars
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν} {χ : S.X} {i : ν} {b : S.β}
  {V : Type} [NormedAddCommGroup V] [NormedSpace C V] {f : S.X → V}

theorem continuous_linear (_ : Site p C A ν) (μ : A →ₗ[C] V) : Continuous μ :=
  letI : NontriviallyNormedField C := .ofNormNeOne ⟨p, norm_pos_iff.1 (Pow.norm_p p C ▸ Pow.inv_p_pos p),
    Pow.norm_p p C ▸ (Pow.inv_p_lt p).ne⟩
  μ.continuous_of_finiteDimensional

theorem reg_linear {P : BallNeighbourhood χ} {f : S.X → A} (h : P.Reg f) (μ : A →ₗ[C] V) : P.Reg fun χ => μ (f χ) :=
  h.map ⟨μ, S.continuous_linear μ⟩

theorem reg_red {Γ : Type} {P : BallNeighbourhood χ} {Z} {w : S.X → Γ → A} (h : P.Sec Z w) (g) : P.Reg fun χ => red C (w χ) g :=
  reg_linear (h.1 g) (IsJet.r (C := C)).toLinearMap

theorem red_mem {w} (h : w ∈ S.Z b χ) : red C w ∈ S.Z₀ b χ :=
  ⟨(S.continuous_linear (IsJet.r (C := C)).toLinearMap).comp h.1, by simp [h.2.1], fun g k => by simp [h.2.2, ψ₀, mul_assoc]⟩

variable (S) in
theorem hol_w (u σ) : Hol (S.w u σ) := (hol_wt σ).comp (onUnits (S.π u))

theorem w_mul (u σ) (χ ψ : S.X) : S.w u σ (χ * ψ) = S.w u σ χ + S.w u σ ψ := by
  rw [w, ← pull_apply, map_mul]; exact wt_mul ..

theorem w_pow (u σ) (χ : S.X) (n : ℕ) : S.w u σ (χ ^ n) = n * S.w u σ χ := by
  rw [w, ← pull_apply, map_pow]; exact wt_pow ..

theorem w_of_finOrder (u σ) (h : IsOfFinOrder χ) : S.w u σ χ = 0 :=
  wt_of_finOrder _ ((pull (onUnits (S.π u))).isOfFinOrder h) σ

theorem w_of_units {u} (k : Emb p (S.K u) → ℤ) (h : ∀ x : (S.K u)ˣ, ‖(x : S.K u)‖ = 1 →
    (χ (S.π u (art _ x)) : C) = algebraMap _ C (∏ σ : Emb p (S.K u), σ x ^ k σ)) (σ) : S.w u σ χ = k σ := by
  refine (wt_eq_int_iff _ k).2 ?_ σ
  filter_upwards [(Units.continuous_val.tendsto 1).eventually (eventually_norm_sub_lt _ one_pos)] with x hx
  exact h x (Pow.norm_of_sub_one (C := PadicAlgCl p) hx)

theorem w_eps (u σ) : S.w u σ S.eps = 1 := by
  have e : ∀ a : ℚ_[p], algebraMap (PadicAlgCl p) C (algebraMap _ _ a) = algebraMap _ _ a := congrFun <|
    (Padic.denseRange_ratCast p).equalizer ((continuous_algebraMap _ C).comp (continuous_algebraMap ℚ_[p] (PadicAlgCl p)))
      (continuous_algebraMap _ C) (by ext; simp)
  refine (wt_of_norm_zpow (k := 1) _ ?_ σ).trans Int.cast_one
  have c : Continuous fun x : (S.K u)ˣ => Algebra.norm ℚ_[p] (x : S.K u) := by
    simp only [Algebra.norm_eq_matrix_det (Module.finBasis ℚ_[p] (S.K u))]
    exact ((Algebra.leftMulMatrix (Module.finBasis ℚ_[p] (S.K u))).toLinearMap.continuous_of_finiteDimensional.comp Units.continuous_val).matrix_det
  filter_upwards [(c.tendsto' 1 1 (by simp)).eventually (eventually_norm_sub_lt _ one_pos)] with x hx
  have h := Pow.norm_of_sub_one hx
  have a := (Padic.norm_le_one_iff_val_nonneg _).1 h.le
  have b := (Padic.norm_le_one_iff_val_nonneg (Algebra.norm ℚ_[p] (x : S.K u))⁻¹).1 (by simp [h])
  rw [Padic.valuation_inv] at b
  refine (S.eps_eq u (art _ x)).trans ?_
  rw [e, padicCyclotomicCharacter₆, cyclotomicCharacter_artinMap, show -(Algebra.norm ℚ_[p] (x : S.K u)).valuation = 0 by omega]; simp

theorem w_of_eq (h : ∀ g, χ (S.π b.1 g) * S.ψ₀ b g = S.eps (S.π b.1 g)) (σ) : S.w b.1 σ χ = (1 - S.wt b (side σ) : ℤ) := by
  obtain ⟨η, hη⟩ := S.toral b
  have a := w_of_units (χ := η) (u := b.1) (fun σ => S.wt b (side σ)) (fun x hx => by
    rw [← hη, ← onUnits_apply, S.crys b x hx, AlgHom.commutes]; rfl) σ
  have e : (χ * η).comp (onUnits (S.π b.1)) = S.eps.comp (onUnits (S.π b.1)) := ext_val fun x =>
    Eq.trans (by rw [ψ₀, hη]; rfl) (h (art _ x))
  have k : S.w b.1 σ (χ * η) = 1 := by rw [w, e]; exact w_eps ..
  rw [w_mul, a] at k
  push_cast; linear_combination k

theorem GeneralAt.flat (h : S.GeneralAt b.1 χ) : S.Flat b χ := fun σ k hk e =>
  h σ (-k) (by have := abs_le.1 (S.wt_le b (side σ)); rw [Finset.mem_Ico] at hk; rw [abs_le]; omega)
    (by push_cast; linear_combination e)

theorem GeneralAt.ne (h : S.GeneralAt b.1 χ) : ∃ g, χ (S.π b.1 g) * S.ψ₀ b g ≠ S.eps (S.π b.1 g) := by
  by_contra! k
  exact h (S.K b.1).val _ (by have := abs_le.1 (S.wt_le b (side (S.K b.1).val)); rw [abs_le]; omega) (w_of_eq k _)

theorem charZero (_ : Site p C A ν) : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective

theorem Special.w_eq (h : S.Special i χ) (σ) : S.w S.v σ χ = (1 - S.wt (S.v, i) (side σ) : ℤ) := w_of_eq (b := (S.v, i)) h.eq σ

theorem Special.flat (h : S.Special i χ) (hb : b = (S.v, i) ∨ ¬ S.Up b) : S.Flat b χ := by
  have := S.charZero
  obtain ⟨u, j⟩ := b
  rcases ne_or_eq u S.v with e | rfl
  · exact (h.other u e).flat (b := (u, j))
  intro σ k hk
  rw [h.w_eq, ← Int.cast_add, Int.cast_ne_zero]
  rw [Finset.mem_Ico] at hk
  rcases hb with e | e
  · cases e; dsimp only at *; omega
  · have := S.big i h.up j (fun k => e ⟨rfl, k⟩) (side σ); dsimp only at *; omega

theorem Special.ne (h : S.Special i χ) (hb : b ≠ (S.v, i)) : ∃ g, χ (S.π b.1 g) * S.ψ₀ b g ≠ S.eps (S.π b.1 g) := by
  have := S.charZero
  obtain ⟨u, j⟩ := b
  rcases ne_or_eq u S.v with e | rfl
  · exact (h.other u e).ne (b := (u, j))
  by_contra! k
  have e := Int.cast_injective ((w_of_eq k (S.K S.v).val).symm.trans (h.w_eq _))
  dsimp only at e
  generalize side (S.K S.v).val = t at e
  by_cases hj : j ∈ S.up
  · obtain ⟨s, x, y⟩ := S.opposite i h.up j hj (by simpa using hb)
    rcases Bool.eq_or_eq_not t s with rfl | rfl <;> omega
  · have := S.big i h.up j hj t; omega

theorem Flat.eventually (h : S.Flat b χ) (P : BallNeighbourhood χ) : ∀ᶠ ψ in P.ballZariskiNhds, S.Flat b ψ :=
  eventually_all.2 fun σ => (eventually_all_finset _).2 fun k hk =>
    (BallNeighbourhood.Reg.of_hol ((S.hol_w _ σ).add (.const (k : C)))).ne (h σ k hk)

theorem eventually_clean (h : χ ∈ S.clean) (P : BallNeighbourhood χ) : ∀ᶠ ψ in P.ballZariskiNhds, ψ ∈ S.clean :=
  let ⟨_, a, b, c⟩ := S.isOpen χ h; ((BallNeighbourhood.Reg.of_hol a).ne b).mono c

theorem exists_nbd_le_radius (χ : S.X) {s : ℝ} (hs : s < 1) : ∃ P : BallNeighbourhood χ, s ≤ P.r := by
  obtain ⟨r, a, b, c⟩ := exists_ball (p := p) χ
  obtain ⟨x, x0, x1⟩ := NormedField.exists_norm_lt_one ℚ_[p]
  obtain ⟨n, h⟩ := exists_pow_lt_of_lt_one x0 (max_lt b hs)
  obtain ⟨ϖ, e⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap _ C x) (n.pos_of_ne_zero fun z => by simpa [z] using h.trans x1)
  rw [← norm_algebraMap' C, ← e, norm_pow] at h x1
  have lt := max_lt_iff.1 (lt_of_pow_lt_pow_left₀ _ (norm_nonneg _) h)
  have one : ‖ϖ‖ < 1 := lt_of_pow_lt_pow_left₀ n zero_le_one (by rwa [one_pow])
  exact ⟨⟨‖ϖ‖, a.trans lt.1, one, fun g k => (c g k).trans lt.1.le, affinoid_ball (p := p) one, ϖ, rfl⟩, lt.2.le⟩

instance (χ : S.X) : Nonempty (BallNeighbourhood χ) := (exists_nbd_le_radius χ zero_lt_one).nonempty

variable (S) in
theorem eps_small {ε : ℝ} (h : 0 < ε) : ∀ᶠ n in atTop, S.eps ^ p ^ n ∈ ball C .univ ε :=
  let ⟨_, _, b, c⟩ := exists_ball (p := p) S.eps; (eventually_pow_mem_ball p C .univ b h).mono fun _ h => h _ c

theorem seq_mem (P : BallNeighbourhood χ) : ∀ᶠ n in atTop, S.seq χ n ∈ P.U := (S.eps_small P.pos).mono fun _ => mul_mem_ball P.lt P.mem

theorem tendsto_apply (χ : S.X) (g) : Tendsto (fun n => (S.seq χ n g : C)) atTop (𝓝 (χ g)) := by
  have : Tendsto (fun n => ((S.eps ^ p ^ n) g : C)) atTop (𝓝 1) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε h =>
    (S.eps_small h).mono fun n k => mem_closedBall_iff_norm.2 (mem_ball_univ.1 k g)
  simpa [seq] using this.const_mul (χ g : C)

theorem tendsto_approx (P : BallNeighbourhood χ) (h : Approx P.U f) : Tendsto (fun n => f (S.seq χ n)) atTop (𝓝 (f χ)) :=
  h.tendsto (seq_mem P) P.mem (tendsto_apply χ)

theorem tendsto_seq_zar (P : BallNeighbourhood χ) : Tendsto (S.seq χ) atTop P.ballZariskiNhds := fun _ ⟨_, a, b, c⟩ =>
  ((seq_mem P).and ((tendsto_approx P a).eventually_ne b)).mono fun _ h => c _ h.1 h.2

theorem tendsto_reg {P : BallNeighbourhood χ} (h : P.Reg f) : Tendsto (fun n => f (S.seq χ n)) atTop (𝓝 (f χ)) := by
  obtain ⟨h, a, b, c⟩ := h
  have := ((tendsto_approx P a).inv₀ b).smul (tendsto_approx P c)
  rw [inv_smul_smul₀ b] at this
  exact this.congr' (((tendsto_approx P a).eventually_ne b).mono fun _ h => inv_smul_smul₀ h _)

theorem seq_gen (h : χ ∈ S.clean) : ∀ᶠ n in atTop, S.seq χ n ∈ S.gen := by
  have := S.charZero
  have P : BallNeighbourhood χ := Classical.ofNonempty
  refine ((tendsto_seq_zar P).eventually (eventually_clean h P)).and (eventually_all.2 fun u => eventually_all.2 fun σ => ?_)
  simp only [abs_le, ← Finset.mem_Icc, eventually_all_finset, seq, w_mul, w_pow, w_eps, mul_one, ← Nat.cofinite_eq_atTop]
  exact fun k _ => ((add_right_injective _).comp (Nat.cast_injective.comp
    (Nat.pow_right_injective (Fact.out : p.Prime).two_le))).tendsto_cofinite.eventually (eventually_cofinite_ne (k : C))

theorem seq_near {Q : S.X → Prop} (h : ∀ᶠ χ in S.E.near C, Q χ) : ∀ᶠ χ in S.E.near C, ∀ n, Q (S.seq χ n) :=
  let ⟨_, _, b, c⟩ := exists_ball (p := p) S.eps; (S.E.eventually_mul_ball h b).mono fun _ h _ => 
    h _ (ball_anti (Set.subset_univ _) (pow_mem_ball b c _))

theorem tendsto_holNear (h : S.E.HolNear f) : ∀ᶠ χ in S.E.near C, Tendsto (fun n => f (S.seq χ n)) atTop (𝓝 (f χ)) :=
  have P : BallNeighbourhood (1 : S.X) := Classical.ofNonempty
  (h.approx P.aff).mono fun χ k => by simpa [seq] using tendsto_approx P k

end ArtinSoluble.L.Crys.Site
