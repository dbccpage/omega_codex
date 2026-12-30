import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Orbits
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Transformation

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke
open SiegelZilberPink Filter Topology Matrix Metric
open scoped Matrix.Norms.Elementwise

variable {p : ℕ} [Fact p.Prime] {g : ℕ}

namespace Orbits
open Siegel (theta realTheta stdChar pairing splitForm IsSimilitude IsMarking HasPeriod)

theorem eventually_stdChar_eq (x : ℚ_[p]) : ∀ᶠ y in 𝓝 x, stdChar p y = stdChar p x := by
  filter_upwards [closedBall_mem_nhds x one_pos] with y hy
  rw [← sub_add_cancel y x, AddChar.map_add_eq_mul,
    Siegel.stdChar_eq_one_iff.2 (mem_closedBall_iff_norm.1 hy), one_mul]

theorem eventually_theta_eq (y : SymplecticIndex g → ℚ_[p]) : ∀ᶠ z in 𝓝 y, ∀ τ : Pt g, theta τ z = theta τ y := by
  have : Tendsto (fun z => (pairing y (z - y) + splitForm (z - y)) / 2) (𝓝 y) (𝓝 0) :=
    Continuous.tendsto' (by unfold pairing splitForm; fun_prop) _ _ (by simp [pairing, splitForm])
  filter_upwards [closedBall_mem_nhds y one_pos, this.eventually (eventually_stdChar_eq 0)] with z hz h τ
  simpa [h] using Siegel.theta_add_integral τ y (mem_closedBall_iff_norm.1 hz)

theorem realTheta_eq_th (τ : Pt g) (y : SymplecticIndex g → ℚ) : realTheta τ (fun i => (y i : ℝ)) = th τ y := by
  refine tsum_congr fun m => ?_
  simp only [Siegel.e, ex, Complex.ofReal_ratCast, ← sub_eq_add_neg, add_sub_assoc]
  congr 3
  simp only [dotProduct, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem lev_and {P Q : ℕ → Prop} (h : Lev P) (h' : Lev Q) : Lev fun M => P M ∧ Q M := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨b, hb, h'⟩ := h'
  exact ⟨a * b, mul_pos ha hb, fun M hM hd => ⟨h M hM (dvd_of_mul_right_dvd hd), h' M hM (dvd_of_mul_left_dvd hd)⟩⟩

theorem lev_mono {P Q : ℕ → Prop} (h : Lev P) (h' : ∀ M, P M → Q M) : Lev Q :=
  h.imp fun _ h => ⟨h.1, fun M a b => h' M (h.2 M a b)⟩

theorem hecke_lemma1 (y : SymplecticIndex g → ℚ_[p]) : Lev fun M => ∃ c i, ∀ τ : Pt g, theta τ y = c * thetaNull₂ M τ i := by
  obtain ⟨r, c, hr⟩ : ∃ (r : SymplecticIndex g → ℚ) (c : ℂ), ∀ τ : Pt g, theta τ y = c * realTheta τ fun i => (r i : ℝ) := by
    choose r hr hn using fun i => Siegel.exists_awayInt_near (y i / 2)
    have hm : ‖y - fun i => ((2 * r i : ℚ) : ℚ_[p])‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      rw [show (y - fun i => ((2 * r i : ℚ) : ℚ_[p])) i = ((2 : ℤ) : ℚ_[p]) * (y i / 2 - r i) by
        simp only [Pi.sub_apply]; push_cast; ring, norm_mul]
      exact mul_le_one₀ (Padic.norm_int_le_one 2) (norm_nonneg _) (hn i)
    have := fun τ : Pt g => Siegel.theta_add_integral τ (fun i => ((2 * r i : ℚ) : ℚ_[p])) hm
    simp only [add_sub_cancel, Siegel.theta_eq_realTheta (p := p) _ (y := fun i => 2 * r i)
      fun i => by simpa using hr i] at this
    exact ⟨_, _, this⟩
  refine ⟨∏ i, (r i).den, Finset.prod_pos fun i _ => (r i).pos, fun M hM hd => ?_⟩
  have : ∀ i, ∃ (a : Fin M) (m : ℤ), r i = (a : ℕ) / M + m := fun i => by
    obtain ⟨k, hk⟩ := (Finset.dvd_prod_of_mem (fun i => (r i).den) (Finset.mem_univ i)).trans hd
    have : NeZero M := ⟨hM.ne'⟩
    obtain ⟨⟨m, a⟩, h⟩ := (Int.divModEquiv M).symm.surjective ((r i).num * k)
    have h : (m * M + (a : ℕ) : ℚ) = (r i).num * k := by exact_mod_cast h
    rw [← Rat.mul_den_eq_num, mul_assoc, ← Nat.cast_mul, ← hk] at h
    exact ⟨a, m, by field_simp; linear_combination -h⟩
  choose a m h using this
  have e : (fun i => (r i : ℝ)) = (fun i => (((a i : ℕ) / M : ℚ) : ℝ)) + fun i => (m i : ℝ) := by
    ext i; simp [h i]
  simp only [e, Siegel.realTheta_add_int, realTheta_eq_th, ← mul_assoc] at hr
  exact ⟨_, a, hr⟩

theorem lev_theta_mulVec (y : SymplecticIndex g → ℚ_[p]) :
    Lev fun M => ∀ γ ∈ principal g M, ∀ τ : Pt g, theta τ (γ.1.map (↑) *ᵥ y) = theta τ y := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (((continuous_id.matrix_mulVec
    (continuous_const (y := y))).tendsto' (1 : Mat g ℚ_[p]) y (one_mulVec y)).eventually (eventually_theta_eq y))
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
  refine ⟨p ^ k, pow_pos (Fact.out : p.Prime).pos k, fun M _ hd γ hγ => h (y := γ.1.map (↑)) ?_⟩
  rw [dist_eq_norm, Matrix.norm_lt_iff hε]
  intro i j
  refine lt_of_le_of_lt ?_ hk
  simpa [one_apply] using (Padic.norm_int_le_pow_iff_dvd (p := p) ((γ.1 - 1) i j) k).2
    (mod_cast mem_principal.1 (principal_le hd hγ) i j)

theorem isSimilitude_of_mem {γ : Sp g} (h : γ ∈ principal g 2) : IsSimilitude 1 γ.1 where
  pairing_eq y z := by
    have : ∀ y z : SymplecticIndex g → ℤ, pairing y z = -(y ⬝ᵥ J (Fin g) ℤ *ᵥ z) := fun y z => by
      simp [pairing, J, dotProduct, fromBlocks_mulVec, neg_mulVec]; ring
    rw [this, this, ← vecMul_transpose γ.1 y, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      SymplecticGroup.mem_iff'.1 γ.2, Units.val_one, one_mul]
  two_dvd y := by
    have : ∀ i, (((γ.1 *ᵥ y) i : ℤ) : ZMod 2) = y i := fun i =>
      ((Int.castRingHom (ZMod 2)).map_mulVec γ.1 y i).trans (by
        rw [show γ.1.map (Int.castRingHom (ZMod 2)) = 1 from h, one_mulVec]; rfl)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (by simp [splitForm, this])

variable (p) in
def IsThetaForm (k : ℕ) (f : Pt g → ℂ) : Prop :=
  Lev fun M => (∃ P : MvPolynomial (LevelCharacteristic g M) ℂ, P.IsHomogeneous k ∧ f = fun τ => P.eval (thetaNull₂ M τ)) ∧
    ∀ γ ∈ principal g M, ∀ σ τ κ, (∀ y : SymplecticIndex g → ℚ_[p], theta σ (γ.1.map (↑) *ᵥ y) = κ * theta τ y) →
      f σ = κ ^ k * f τ

theorem isThetaForm_theta (y : SymplecticIndex g → ℚ_[p]) : IsThetaForm p 1 fun τ : Pt g => theta τ y :=
  lev_mono (lev_and (hecke_lemma1 y) (lev_theta_mulVec y)) fun M ⟨⟨c, i, h⟩, h'⟩ =>
    ⟨⟨_, MvPolynomial.isHomogeneous_C_mul_X c i, by simp [h]⟩, fun γ hγ σ τ κ e => by
      rw [pow_one, ← e, h' γ hγ]⟩

theorem isThetaForm_const (c : ℂ) : IsThetaForm p 0 fun _ : Pt g => c :=
  ⟨1, one_pos, fun M _ _ => ⟨⟨_, MvPolynomial.isHomogeneous_C _ c, by simp⟩, by simp⟩⟩

namespace IsThetaForm
variable {k l : ℕ} {f f' : Pt g → ℂ}

theorem add (h : IsThetaForm p k f) (h' : IsThetaForm p k f') : IsThetaForm p k fun τ => f τ + f' τ :=
  lev_mono (lev_and h h') fun M ⟨⟨⟨P, hP, e⟩, h⟩, ⟨Q, hQ, e'⟩, h'⟩ => ⟨⟨_, hP.add hQ, by simp [e, e']⟩,
    fun γ hγ σ τ κ e => by simp only [h γ hγ σ τ κ e, h' γ hγ σ τ κ e, mul_add]⟩

theorem mul (h : IsThetaForm p k f) (h' : IsThetaForm p l f') : IsThetaForm p (k + l) fun τ => f τ * f' τ :=
  lev_mono (lev_and h h') fun M ⟨⟨⟨P, hP, e⟩, h⟩, ⟨Q, hQ, e'⟩, h'⟩ => ⟨⟨_, hP.mul hQ, by simp [e, e']⟩,
    fun γ hγ σ τ κ e => by simp only [h γ hγ σ τ κ e, h' γ hγ σ τ κ e]; ring⟩

theorem pow (h : IsThetaForm p 1 f) : ∀ k, IsThetaForm p k fun τ => f τ ^ k
  | 0 => isThetaForm_const 1
  | k + 1 => (h.pow k).mul h

theorem continuousOn (I : OrbitInputs) (h : IsThetaForm p k f) : ContinuousOn f (siegel g) := by
  obtain ⟨M, hM, h⟩ := lev_and h (I.levels g)
  obtain ⟨⟨⟨P, -, rfl⟩, -⟩, 𝒯, -, -, _, _, _, -, -, -, -, -, hb⟩ := h M hM dvd_rfl
  exact P.continuous_eval.comp_continuousOn (continuousOn_pi.2 fun i => (hb.hol i).continuousOn)

theorem exists_closed (I : OrbitInputs) (h : IsThetaForm p k f) :
    ∃ Γ ≤ principal g 2, Congruence Γ ∧ Closed (forms Γ) {τ ∈ siegel g | f τ = 0} := by
  obtain ⟨M, hM, h⟩ := lev_and h (I.levels g)
  obtain ⟨⟨⟨P, hP, e⟩, h⟩, 𝒯, hl⟩ := h M hM dvd_rfl
  have hle : principal g M ≤ principal g 2 := principal_le (dvd_trans ⟨2, rfl⟩ hl.2.1)
  refine ⟨_, hle, congruence_principal hM, (I.closed_iff g M 𝒯 hl _ (fun _ => mem_principal.2) _).2
    ⟨⟨{f}, Set.singleton_subset_iff.2 ⟨k, P, hP, fun _ => trivial, e⟩, by simp⟩,
      subset_antisymm ?_ (subset_orb _ _)⟩⟩
  rintro _ ⟨γ, hγ, τ, hτ, rfl⟩
  obtain ⟨hs, κ, -, -, -, hκ⟩ := Siegel.transformation p _ γ.1 (isSimilitude_of_mem (hle hγ)) τ hτ.1
  exact ⟨hs, (h γ hγ _ τ κ hκ).trans (by rw [hτ.2, mul_zero])⟩

end IsThetaForm

theorem exists_isThetaForm {κ R : Type} [CommRing R] (ι : R →+* ℂ) (y : κ → SymplecticIndex g → ℚ_[p]) (y₀ : SymplecticIndex g → ℚ_[p])
    (Q : MvPolynomial κ R) : ∃ k f, IsThetaForm p k f ∧ ∀ τ : Pt g, theta τ y₀ ≠ 0 →
      f τ = theta τ y₀ ^ k * Q.eval₂ ι fun i => theta τ (y i) / theta τ y₀ := by
  induction Q using MvPolynomial.induction_on with
  | C c => exact ⟨0, _, isThetaForm_const (ι c), by simp⟩
  | add P Q hP hQ =>
    obtain ⟨k, f, hf, e⟩ := hP
    obtain ⟨l, f', hf', e'⟩ := hQ
    refine ⟨_, _, (hf.mul ((isThetaForm_theta y₀).pow l)).add (((isThetaForm_theta y₀).pow k).mul hf'), fun τ h => ?_⟩
    simp only [e τ h, e' τ h, MvPolynomial.eval₂_add]
    ring
  | mul_X P i hP =>
    obtain ⟨k, f, hf, e⟩ := hP
    refine ⟨_, _, hf.mul (isThetaForm_theta (y i)), fun τ h => ?_⟩
    simp only [e τ h, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, pow_succ]
    field_simp

theorem hasPeriod_act {ψ : ℚ_[p] → ℂ} {ϑ : (SymplecticIndex g → ℚ_[p]) → ℂ} {τ : Pt g} {u : Mat g ℤ_[p]}
    (h : HasPeriod ψ ϑ τ u) {γ : Mat g ℤ} (hγ : IsSimilitude 1 γ) : HasPeriod ψ ϑ (act γ τ) (γ.map (↑) * u) := by
  obtain ⟨hτ, ⟨ν, hu, hψ⟩, c, hc⟩ := h
  obtain ⟨hs, κ, h0, -, -, hκ⟩ := Siegel.transformation p _ γ hγ τ hτ
  refine ⟨hs, ⟨ν, by simpa using (hγ.map (Int.castRingHom ℤ_[p])).mul hu, hψ⟩, c / κ, fun y => ?_⟩
  have : Siegel.act (γ.map (↑) * u) y = γ.map (↑) *ᵥ Siegel.act u y := by
    rw [Siegel.act, Siegel.act, mulVec_mulVec]
    exact congrArg (· *ᵥ y) (Matrix.map_mul (f := PadicInt.Coe.ringHom))
  rw [this, show act γ τ = Siegel.moebius γ τ from rfl, hκ, hc]
  field_simp

theorem isCompact_isMarking (ψ : ℚ_[p] → ℂ) : IsCompact {u : Mat g ℤ_[p] | IsMarking ψ u} := by
  have : CompactSpace (Mat g ℤ_[p]) := inferInstanceAs (CompactSpace (SymplecticIndex g → SymplecticIndex g → ℤ_[p]))
  have hν : Continuous fun x : ℤ_[p]ˣ × Mat g ℤ_[p] => (x.1 : ℤ_[p]) := Units.continuous_val.comp continuous_fst
  have hu : ∀ y i, Continuous fun x : ℤ_[p]ˣ × Mat g ℤ_[p] => (x.2 *ᵥ y) i := fun y i =>
    (continuous_apply i).comp (continuous_snd.matrix_mulVec continuous_const)
  have h2 : IsClosed {x : ℤ_[p] | 2 ∣ x} := by
    convert (isCompact_range (continuous_const_mul (2 : ℤ_[p]))).isClosed
    exact Set.ext fun x => exists_congr fun _ => eq_comm
  have : IsClosed {x : ℤ_[p]ˣ × Mat g ℤ_[p] | (∀ y z, pairing (x.2 *ᵥ y) (x.2 *ᵥ z) = x.1 * pairing y z) ∧
      (∀ y, 2 ∣ splitForm (x.2 *ᵥ y) - x.1 * splitForm y) ∧ ∀ t, ψ t = stdChar p ((x.1 : ℤ_[p]) * t)} := by
    simp only [Set.setOf_and, Set.setOf_forall]
    refine .inter (isClosed_iInter fun y => isClosed_iInter fun z => isClosed_eq ?_ (hν.mul continuous_const))
      (.inter (isClosed_iInter fun y => h2.preimage (.sub ?_ (hν.mul continuous_const)))
        (isClosed_iInter fun t => isClosed_eq continuous_const ?_))
    · exact continuous_finset_sum _ fun i _ => ((hu _ _).mul (hu _ _)).sub ((hu _ _).mul (hu _ _))
    · exact continuous_finset_sum _ fun i _ => (hu _ _).mul (hu _ _)
    · exact ((IsLocallyConstant.iff_eventually_eq _).2 eventually_stdChar_eq).continuous.comp
        ((continuous_subtype_val.comp hν).mul continuous_const)
  convert this.isCompact.image continuous_snd
  exact Set.ext fun u => ⟨fun ⟨ν, h, e⟩ => ⟨(ν, u), ⟨h.1, h.2, e⟩, rfl⟩,
    fun ⟨x, h, e⟩ => e ▸ ⟨x.1, ⟨h.1, h.2.1⟩, h.2.2⟩⟩

end Orbits
end MainClauses.AnabelianReciprocity.Forms.Hecke
