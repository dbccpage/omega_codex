import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.ProductModel
import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.KroneckerProduct

namespace ArthurParameters.Spectator.Round

open RamanujanBound Function Module Filter

noncomputable section

theorem leading_nonneg {c : ℝ} (a b : ℝ) (h : ∀ᶠ n : ℕ in atTop, 0 ≤ a + n * b + n ^ 2 * c) : 0 ≤ c := Plane.slope_nonneg (|a| + b) <| by
  filter_upwards [h, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1] with n h l
  exact nonneg_of_mul_nonneg_right (by nlinarith [le_abs_self a, abs_nonneg a]) (one_pos.trans_le l)

def shift (n : ℕ) (x : Germ (atTop : Filter ℤ) ℝ) : Germ (atTop : Filter ℤ) ℝ := x.compTendsto (· + n) (tendsto_atTop_add_const_right _ _ tendsto_id)

def second (x : Germ (atTop : Filter ℤ) ℝ) := shift 2 x - shift 1 x - shift 1 x + shift 0 x

theorem second_add (x y) : second (x + y) = second x + second y := by
  have (n : ℕ) : shift n (x + y) = shift n x + shift n y := Germ.inductionOn₂ x y fun _ _ => rfl
  simp only [second, this]
  abel

theorem second_eq {f : ℤ → ℝ} {d : ℝ} : second f = d • 1 ↔ ∀ᶠ j in atTop, f (j + 2) - f (j + 1) - f (j + 1) + f j = d * 1 :=
  Germ.coe_eq.trans (eventually_congr (.of_forall fun j => by simp))

variable {k : Type} [Field k] {ℜ : (base k 5).Alg} [IsMulCommutative ℜ.B] {Q : ℕ}

namespace Plane

open Line

variable {K : Type} [CommRing K] [Algebra k K] {c : ℕ} {P : Plane k K c} {F : K →+* K} {L L' M T : P.Line} (R : Rees ℜ (fun j => P.S j j) P.coords)

abbrev Line.Dual.frame (D : L.Dual 1 P.coords (.id K)) : Frame (lattice R .id L) where
  ι := Fin 3
  twist := D.twist
  c := D.c
  l a := .mulLeft (D.s a)
  l_smul _ _ _ := mul_left_comm ..
  l_mem a _ _ m := Γ_le_S (mul_Γ (D.s_mem a) m rfl)
  x := D.σ
  x_mem := D.σ_mem
  sum i _ v _ := by simp only [← D.sum, dotProduct, Finset.sum_mul, smul_eq_mul, AddMonoidHom.coe_mulLeft, RingHom.id_apply, mul_right_comm _ v]

variable {R} in
theorem Line.Dual.exists_frame (D : L.Dual 1 P.coords (.id K)) {hF : P.RaisesCoordinatesToPowers F 1 Q} (h : Sim F L L') (Φ : Frame (lattice R hF M)) (e : L' + M = T) :
    ∃ U : Frame (lattice R hF T), U.bundle = kron (D.frame R).bundle Φ.bundle := by
  obtain ⟨u, f, g⟩ := h
  have H {L L' : P.Line} {u : K} (h : ∀ i, ∀ x ∈ L i, u * F x ∈ L' i) {n : ℤ} {x} (m : x ∈ (L + n • P.h₁ + ((1 : ℕ) * n) • P.h₂).Γ) :
      u * F x ∈ (L' + n • P.h₁ + (Q * n) • P.h₂).Γ := mem_Γ.2 fun i =>
    Submodule.mul_induction_on (Line.cast (mem_Γ.1 m i) : x ∈ (L + (n • P.h₁ + n • P.h₂)) i)
      (fun x a z b => by rw [map_mul, ← mul_assoc]; exact mul_mem (h i x a) (hF.res b)) (by simp +contextual [mul_add, add_mem])
  have mul (x z) : u⁻¹.1 * F x * (u * F z) = F (x * z) := by rw [mul_mul_mul_comm]; simp
  refine ⟨Dual.mul ⟨D.twist, D.c, fun a => u⁻¹.1 * F (D.s a), fun i a => u * F (D.σ i a), fun a => H g (D.s_mem a), fun i a => H f (D.σ_mem i a),
    fun i => by simpa only [dotProduct, mul, map_sum, RingHom.id_apply] using congrArg F (D.sum i)⟩ Φ e, ?_⟩
  unfold Frame.bundle kron
  congr 1
  refine funext fun i => Matrix.ext fun a b => R.eq (R.lift_mem ..) (deg_mul (R.lift_mem ..) (R.lift_mem ..) rfl) ?_
  refine (Frame.hom_lift _ a (Frame.x_mem _ i b) (sub_add_cancel ..)).trans (.symm ((map_mul ..).trans ?_))
  refine congr($((D.frame R).hom_lift a.1 (Frame.x_mem _ i b.1) (sub_add_cancel ..)) * $(Φ.hom_lift a.2 (Φ.x_mem i b.2) (sub_add_cancel ..))).trans ?_
  exact (Φ.l_smul ..).symm.trans (congrArg (Φ.l a.2) ((congrArg (· * _) (mul ..).symm).trans (mul_assoc ..)))

variable [Module.Finite (base k 5).A ℜ.B]

theorem second_hilb (N : (variety ℜ).Mod) [Module.Finite ℜ.B N] : second (hilb N) = form (twisted R N) (P.h₁ + P.h₂) (P.h₁ + P.h₂) := by
  have H (n : ℕ) (L) (e : L = (n : ℤ) • P.h₁ + (n : ℤ) • P.h₂) : twisted R N L = shift n (hilb N) :=
    (twisted_eq N (twistFrame R n e)).trans <| hilb_congr (N := N.twist n) fun j => finrank_eq_of_bijOn ⟨⟨fun x => x.1 (), fun _ _ => rfl⟩, fun _ _ => rfl⟩
      ⟨fun _ m => m () trivial, fun _ _ _ _ e => Subtype.ext (funext fun _ => e), fun x m => ⟨⟨fun _ => x, inside_of fun i => funext fun a => by
        have : R.lift 0 1 = coord ℜ i ^ 0 := R.eq (R.lift_mem ..) (deg_pow i 0) (by simpa using R.hom_lift (P.one le_rfl le_rfl))
        simp [column, this]⟩, fun _ _ => m, rfl⟩⟩
  rw [form, H 2 _ (by lines), H 1 _ (by lines), H 0 _ (by lines), second]

end Plane

namespace Model

open Plane Line

variable [Infinite k] [Module.Finite (base k 5).A ℜ.B] {q b m : ℕ} (X : Model ℜ q b m) {F : X.K →+* X.K} {hF : X.P.RaisesCoordinatesToPowers F 1 Q}
  (N : (variety ℜ).Mod) [Module.Finite ℜ.B N]

theorem exists_ranks (fix : ∀ j, ∀ x ∈ X.P.S j 0, F x = x) (U : Frame (lattice X.R hF 0)) : ∃ r : X.ι → ℝ,
    (∀ L M, form (twisted X.R N) L M = (∑ s, r s * (X.part s).dot L M) • 1) ∧
    second (hilb (times N U.bundle)) = (2 * Q * ∑ s, r s * (X.part s).dot X.P.h₁ X.P.h₂) • 1 := by
  classical
  revert N
  refine devissage X.R X.part X.sum (fun N _ d z hz u kills => ⟨0, fun L M => ?_, ?_⟩) (fun N _ s g h => ⟨Pi.single s 1, fun L M => ?_, ?_⟩)
    fun A N B _ _ _ e ⟨r, x, y⟩ => ?_
  · exact (form_cls (twistFrame X.R 0) (additiveOn_hilb N kills) hz u L M).trans (by simp)
  · exact (second_hilb X.R _).trans ((form_cls (twistFrame X.R 0) (additiveOn_hilb _ fun _ => Subtype.ext (funext fun _ => kills _)) hz u _ _).trans (by simp))
  · have H (L) : twisted X.R N L = ↑fun j : ℤ => (X.part s).χ ((j + g) • X.P.h₁ + (j + g) • X.P.h₂ + L) := (h.twisted_eq L).trans <| Germ.coe_eq.2 <|
      ((tendsto_atTop_add_const_right _ g tendsto_id).eventually ((X.part s).exists_acyclic Line.gen_zero L)).mono fun j a =>
        .trans (congrArg _ (by lines)) ((a 0).eq (by simp only [id]; lines)).symm
    simp only [form, H]
    exact Germ.coe_eq.2 (.of_forall fun j => by simpa [Pi.single_apply, add_assoc, Part.dot_eq, form] using (X.part s).quadratic ((j + g) • X.P.h₁ + (j + g) • X.P.h₂) L M)
  · obtain ⟨n, a⟩ := (X.part s).eventually_twist.exists
    have H : hilb (times N U.bundle) = ↑fun j : ℤ => (X.part s).χ (0 + (j + g) • X.P.h₁ + (Q * (j + g)) • X.P.h₂) := (h.hilb_eq fix U).trans <| Germ.coe_eq.2 <| by
      filter_upwards [eventually_ge_atTop (n - g), eventually_ge_atTop (q - g)] with j _ _
      exact ((a.mono (j + g - n) (Q * (j + g) - q) (by omega) (by nlinarith [hF.pos.2])).eq (by lines)).symm
    refine H ▸ second_eq.2 (.of_forall fun j => ?_)
    simp only [(X.part s).χ_eq (_ + _)]
    simp [Pi.single_apply, (X.part s).dot_comm X.P.h₂ X.P.h₁]
    ring
  · have H (L M) : form (twisted X.R N) L M = form (twisted X.R A) L M + form (twisted X.R B) L M := by
      have (L : X.P.Line) : twisted X.R N L = twisted X.R A L + twisted X.R B L := by
        obtain ⟨U⟩ := nonempty_frame (twistFrame X.R 0) L
        simp only [twisted_eq _ U, e]
      simp only [form, this]
      abel
    simp only [H, e, second_add, x, y]
    exact ⟨fun ⟨t, a, b⟩ => ⟨t + r, by simp [a, b, add_mul, Finset.sum_add_distrib, mul_add, add_smul]⟩,
      fun ⟨t, a, b⟩ => ⟨t - r, by simp [← a, ← b, sub_mul, mul_sub, sub_smul]⟩⟩

theorem second_of_ranks {r : X.ι → ℝ} (h : ∀ L M, form (twisted X.R N) L M = (∑ s, r s * (X.part s).dot L M) • 1) :
    second (hilb N) = (2 * ∑ s, r s * (X.part s).dot X.P.h₁ X.P.h₂) • 1 := by
  simp [second_hilb X.R, h, Part.dot_comm _ X.P.h₂ X.P.h₁, mul_add, Finset.sum_add_distrib, two_mul]

theorem second_times (fix : ∀ j, ∀ x ∈ X.P.S j 0, F x = x) (U : Frame (lattice X.R hF 0)) : second (hilb (times N U.bundle)) = (Q : ℝ) • second (hilb N) := by
  obtain ⟨r, a, b⟩ := X.exists_ranks N fix U
  rw [b, X.second_of_ranks N a]
  module

include X in
theorem exists_degree {d : ℝ} (h : ∀ᶠ j : ℕ in atTop, d * j ^ 2 ≤ finrank k (N.deg j)) : ∃ D ≥ 2 * d, second (hilb N) = D • 1 := by
  obtain ⟨r, a, -⟩ := X.exists_ranks N (fun _ _ _ => rfl) (twistFrame X.R 0)
  obtain ⟨D, e⟩ : ∃ D : ℝ, second (hilb N) = D • 1 := ⟨_, X.second_of_ranks N a⟩
  obtain ⟨n, H⟩ := eventually_atTop.1 (second_eq.1 e)
  obtain ⟨a, b, H⟩ : ∃ a b : ℝ, ∀ j ≥ n, finrank k (N.deg j) - D * j ^ 2 / 2 = a + (j - n) * b :=
    ⟨_, _, fun _ => affine_of_step (f := fun j => finrank k (N.deg j) - D * j ^ 2 / 2) fun j l => by rw [add_assoc j, one_add_one_eq_two]; push_cast; linarith [H j l]⟩
  refine ⟨D, sub_nonneg.1 (leading_nonneg (2 * (a - n * b)) (2 * b) ?_), e⟩
  filter_upwards [h, tendsto_natCast_atTop_atTop.eventually_ge_atTop n] with j h l
  have := H j l
  push_cast at this
  linarith

theorem sum_form {I : Type} [Fintype I] {a : I → ℝ} {L M : I → X.P.Line} {δ : ℝ} (h : ∀ s, ∑ i, a i * (X.part s).dot (L i) (M i) = δ * (X.part s).dot X.P.h₁ X.P.h₂) :
    ∑ i, a i • form (twisted X.R N) (L i) (M i) = (δ / 2) • second (hilb N) := by
  obtain ⟨r, e, -⟩ := X.exists_ranks N (fun _ _ _ => rfl) (twistFrame X.R 0)
  simp only [X.second_of_ranks N e, e, smul_smul, ← Finset.sum_smul, Finset.mul_sum]
  refine congrArg (· • _) (Finset.sum_comm.trans (Finset.sum_congr rfl fun s _ => ?_))
  simp only [mul_left_comm (a _), ← Finset.mul_sum, h]
  ring

end Model

end

end ArthurParameters.Spectator.Round
