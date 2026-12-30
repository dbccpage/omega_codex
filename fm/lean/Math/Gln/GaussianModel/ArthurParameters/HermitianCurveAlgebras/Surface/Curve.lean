import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Surface.FiltrationGrowth

namespace ArthurParameters.Spectator.Surface.Cover

open PowerSeries Function
open scoped Polynomial

noncomputable section

variable {k R : Type} [Field k] [CommRing R] {L : Lines k} (Y : Cover L) (σ : k ≃+* k) {j : ℕ}

def Cut (_ : k ≃+* k) : Type := Y.O ⧸ Ideal.span {Y.a}

instance : CommRing (Y.Cut σ) := inferInstanceAs (CommRing (Y.O ⧸ Ideal.span {Y.a}))

def toCut : Y.O →+* Y.Cut σ := Ideal.Quotient.mk _

instance : Algebra k (Y.Cut σ) := (((Y.toCut σ).comp (algebraMap k _)).comp σ.symm.toRingHom).toAlgebra

theorem toCut_surjective : Surjective (Y.toCut σ) := Ideal.Quotient.mk_surjective

theorem toCut_eq_zero (f) : Y.toCut σ f = 0 ↔ Y.a ∣ f := Ideal.Quotient.eq_zero_iff_dvd ..

theorem smul_toCut (c : k) (f) : c • Y.toCut σ f = Y.toCut σ (σ.symm c • f) := by rw [Algebra.smul_def _ f, map_mul]; rfl

def lift (f : Y.O →+* R) (h : f Y.a = 0) : Y.Cut σ →+* R :=
  Ideal.Quotient.lift _ f fun _ m => by obtain ⟨_, rfl⟩ := Ideal.mem_span_singleton.1 m; simp [h]

def liftAlg [Algebra k R] (f : Y.O →+* R) (h : f Y.a = 0) (e : ∀ c, f (algebraMap k _ c) = algebraMap k _ (σ c)) : Y.Cut σ →ₐ[k] R :=
  ⟨Y.lift σ f h, fun c => (e (σ.symm c)).trans (by simp)⟩

def branch (g : Y.G) : Y.Cut σ →+* k⟦X⟧ := Y.lift σ (Y.cur g) (curveRestriction_a_eq_zero g)

@[simp] theorem branch_toCut (g f) : Y.branch σ g (Y.toCut σ f) = Y.cur g f := rfl

def image : Filt k (Y.Cut σ) where
  F j := ⟨(Y.F j).toAddSubmonoid.map (Y.toCut σ), by rintro c _ ⟨f, h, rfl⟩; exact ⟨_, (Y.F j).smul_mem _ h, (smul_toCut ..).symm⟩⟩
  one _ := ⟨1, one_F, rfl⟩
  mul := by rintro i j _ _ ⟨f, a, rfl⟩ ⟨g, b, rfl⟩; exact ⟨_, mul_F a b, rfl⟩

def cutFilt : Filt k (Y.Cut σ) := (Y.image σ).saturate (x := Y.toCut σ Y.w) ⟨_, Y.w_F, rfl⟩

theorem curveRestriction_w_ne_zero_and_constantCoeff (g) : Y.cur g Y.w ≠ 0 ∧ constantCoeff (Y.cur g Y.w) = 0 := by
  obtain ⟨c, n, f, e⟩ := Y.b_pow
  have e : (L.poly : k⟦X⟧) ^ (L.κ + 1) = c • Y.cur g Y.w := by simpa [sub_eq_zero] using congr(Y.cur g $e)
  exact ⟨fun z => by simp [z, L.poly_ne] at e, by simpa [L.coeff_zero, n] using congr(constantCoeff $e)⟩

theorem eq_zero_of_isIntegral [Algebra k R] (φ : R →+* k⟦X⟧) {f : R} (h : IsIntegral k f) (z : constantCoeff (φ f) = 0) : φ f = 0 := by
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  by_contra n
  have := (h.map (Ideal.Quotient.mkₐ k (RingHom.ker φ))).isUnit (mt Ideal.Quotient.eq_zero_iff_mem.1 n)
  exact ((this.map φ.kerLift).map constantCoeff).ne_zero z

namespace Dual

variable {Y} (D : Y.Dual)
include D

variable {σ} in
theorem cut_ext {f f' : Y.Cut σ} (h : ∀ g, Y.branch σ g f = Y.branch σ g f') : f = f' := by
  obtain ⟨x, e⟩ := Y.toCut_surjective σ (f - f')
  rw [← sub_eq_zero, ← e, toCut_eq_zero]
  exact D.a_dvd fun g => by rw [← Y.branch_toCut σ, e, map_sub, h, sub_self]

theorem cut_steady : ∃ c, Steady (Y.image σ) (Y.toCut σ Y.w) c ∧ ∀ j ≥ c, Y.cutFilt σ j = Y.image σ j := D.steady.imp fun _ h =>
  have := h.quotient (F' := Y.image σ) _ (Y.toCut_eq_zero σ) fun _ _ => .rfl
  ⟨this, fun _ => this.saturate_eq _ ((Y.toCut_surjective σ).forall.2 fun f => (Y.exists_F f).imp fun _ m => ⟨f, m, rfl⟩)⟩

theorem cut_fg (j : ℕ) : (Y.cutFilt σ j).FG := by
  obtain ⟨c, -, e⟩ := D.cut_steady σ
  let ψ : Y.O →ₛₗ[(σ : k →+* k)] Y.Cut σ := ⟨Y.toCut σ, by simp [smul_toCut]⟩
  exact ((Module.Finite.iff_fg.1 (D.finite (j + c))).map ψ).of_le fun f h => (e (j + c) (by omega)).le (Filt.mono _ h (by omega))

theorem cut_saturated (j : ℤ) (f) : Y.toCut σ Y.w * f ∈ (Y.cutFilt σ).int (j + 1) ↔ f ∈ (Y.cutFilt σ).int j := by
  obtain l | l := lt_or_ge j 0
  · rw [Filt.int_neg _ l]
    refine ⟨fun h => D.cut_ext fun g => ?_, by simp +contextual⟩
    have m : Y.toCut σ Y.w * f ∈ Y.cutFilt σ 0 := by
      obtain z | ⟨n, e⟩ := Filt.mem_int _ h
      exacts [z ▸ zero_mem _, by rwa [show j + 1 = 0 by omega] at h]
    have := IsIntegral.of_mem_of_fg ((Y.cutFilt σ 0).toSubalgebra (Filt.one _ 0) fun _ _ => (Y.cutFilt σ).mul) (D.cut_fg σ 0) _ m
    simpa [Y.curveRestriction_w_ne_zero_and_constantCoeff g] using eq_zero_of_isIntegral (Y.branch σ g) this
  lift j to ℕ using l
  exact ⟨fun ⟨n, h⟩ => ⟨n + 1, by rw [pow_succ, mul_assoc]; exact Filt.mono _ (i := j + 1 + n) h (by omega)⟩,
    fun h => (Y.cutFilt σ).mul' (i := 1) (n := j + 1) (Filt.mem_saturate _ ⟨_, Y.w_F, rfl⟩) h⟩

variable (p : ℕ) [hp : Fact p.Prime] [CharP k p] [PerfectField k]

theorem cut_split : ∃ τ : Y.Cut σ →+ Y.Cut σ, τ 1 = 1 ∧ (∀ a f, τ (a ^ p * f) = a * τ f) ∧
    ∀ j, ∀ f ∈ Y.cutFilt σ (p * j), τ f ∈ Y.cutFilt σ (j + (L.κ + 1)) := by
  have := charP_of_injective_algebraMap' k (A := k⟦X⟧) p
  have ex : ∀ f : Y.Cut σ, ∃ h, ∀ g, Y.branch σ g h ^ p = keep p L.euler (Y.branch σ g f) :=
    (Y.toCut_surjective σ).forall.2 fun f => let ⟨h, e, _⟩ := D.exists_split p f; ⟨Y.toCut σ h, e⟩
  choose τ h using ex
  have ext {f f'} (e : ∀ g, Y.branch σ g f ^ p = Y.branch σ g f' ^ p) : f = f' := D.cut_ext fun g => frobenius_inj _ p (e g)
  have mul (a f) : τ (a ^ p * f) = a * τ f := ext fun g => by simp [mul_pow, h, keep_mul]
  refine ⟨.mk' τ fun _ _ => ext fun g => by simp [add_pow_char, h], ext fun g => by simpa [h] using L.keep_euler p 0 0 1, mul, fun j f ⟨n, m⟩ => ⟨n, ?_⟩⟩
  obtain ⟨x, hx, e⟩ := (Y.image σ).pow_mul ⟨_, Y.w_F, rfl⟩ m (Nat.le_mul_of_pos_right n hp.1.pos)
  obtain ⟨y, a, b⟩ := D.exists_split p x
  exact ⟨y, F_mono (b (j + n) (F_mono hx (by linarith))) (by omega), .trans (ext fun g => by rw [← pow_mul, ← e, h]; exact a g) (mul ..)⟩

include p hp

theorem exists_idempotent (g : Y.G) : ∃ ε, Y.branch σ g ε = 1 ∧ ∀ f, Y.branch σ g f = 0 → ε * f = 0 := by
  have := D.finiteType
  have := Algebra.FiniteType.isNoetherianRing k Y.O
  have := isNoetherianRing_of_surjective _ _ _ (Y.toCut_surjective σ)
  refine (Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (RingHom.ker (Y.branch σ g)) (RingHom.ker (Y.branch σ g)) (IsNoetherian.noetherian _) fun f h => ?_).imp
    fun _ h => ⟨by simpa [sub_eq_zero] using h.1, h.2⟩
  obtain ⟨f, rfl⟩ := Y.toCut_surjective σ f
  refine sup_le (c := Ideal.comap (Y.toCut σ) (RingHom.ker (Y.branch σ g) * RingHom.ker (Y.branch σ g))) ?_ ?_ (D.ker_le p g h)
  · simp [(Y.toCut_eq_zero σ _).2 dvd_rfl]
  · rw [sq]; exact Ideal.le_comap_mul (Y.toCut σ) (K := RingHom.ker (Y.branch σ g)) (L := RingHom.ker (Y.branch σ g))

theorem components : ∃ (S : Type) (_ : Fintype S) (ε : S → Y.Cut σ), CompleteOrthogonalIdempotents ε ∧ ∀ s, ∃ g, ∀ f, ε s * f = 0 ↔ Y.branch σ g f = 0 := by
  classical
  choose ε one zero using D.exists_idempotent σ p
  have le {g f} (h : Y.branch σ g f = 1) : ε g * f = ε g := by simpa [mul_sub, sub_eq_zero] using zero g (f - 1) (by simp [h])
  have cases (g h) : Y.branch σ g (ε h) = 0 ∨ Y.branch σ g (ε h) = 1 := IsIdempotentElem.iff_eq_zero_or_one.1 (.map (le (one h)) _)
  have ne {g h} (n : ε h ≠ ε g) : Y.branch σ g (ε h) = 0 := (cases g h).resolve_right fun e => by
    obtain z | z := cases h g
    · simpa [e, one] using congr(Y.branch σ g $(zero _ _ z))
    · exact n (by rw [← le z, mul_comm, le e])
  refine ⟨Set.range ε, inferInstance, (↑), ⟨⟨?_, ?_⟩, D.cut_ext fun g => ?_⟩, ?_⟩
  · rintro ⟨_, g, rfl⟩; exact le (one g)
  · rintro ⟨_, g, rfl⟩ ⟨_, h, rfl⟩ n; exact zero _ _ (ne fun e => n (Subtype.ext e.symm))
  · rw [map_sum, Fintype.sum_eq_single ⟨_, g, rfl⟩, one, map_one]
    rintro ⟨_, h, rfl⟩ n; exact ne fun e => n (Subtype.ext e)
  · rintro ⟨_, g, rfl⟩; exact ⟨g, fun f => ⟨fun z => by simpa [one] using congr(Y.branch σ g $z), zero g f⟩⟩

end Dual

end

end ArthurParameters.Spectator.Surface.Cover
