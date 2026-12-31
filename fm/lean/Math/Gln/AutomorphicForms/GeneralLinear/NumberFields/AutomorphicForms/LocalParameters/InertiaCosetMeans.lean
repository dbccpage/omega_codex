import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.StepStatements
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.RationalLocalFactor

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open GaussianFoundations QuaternionForms QuaternionForms.Local.Fields
open GaussianFoundations.Motives (Qbar GalQ)
open Automorphic (IsChar ind)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top
namespace Mean
open OnePrime Polynomial
variable {p : Nat.Primes}

theorem haar : (∀ {χ : LG p → ℂ} {M}, FactorOf (WeilGroup.Basic p) χ M → ∃ (b : ℕ → ℂ) (d : ℝ), (∀ k, ‖b k‖ ≤ d) ∧ ∀ s : ℂ, 0 < s.re → M s = exp (Zeros.LFun.loc b p s)) ∧
    ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {π : Representation ℂ (WeilGroup p) V}, IsUnitaryRep π → ∀ w,
      ⨍ τ : WeilGroup.inertia p, LinearMap.trace ℂ V (π (w * τ)) ∂Measure.haar = LinearMap.trace ℂ _ (π.toInvariants (WeilGroup.inertia p) w) := by
  borelize ↥Lie.S3
  let μ := ((Measure.haar (G := WeilGroup.inertia p) Set.univ)⁻¹ • Measure.haar (G := WeilGroup.inertia p)).prod ((Measure.haar (G := Lie.S3) Set.univ)⁻¹ • Measure.haar (G := Lie.S3))
  let j : WeilGroup.inertia p × Lie.S3 →* LG p := (WeilGroup.inertia p).subtype.prodMap (.id _)
  have c : Continuous j := continuous_subtype_val.prodMap continuous_id
  have r : ∀ g : LG p, g ∈ j.range ↔ WeilGroup.deg g.1 = 0 := fun g => ⟨fun ⟨τ, e⟩ => e ▸ mem_inertia.1 τ.1.2, fun h => ⟨(⟨_, mem_inertia.2 h⟩, g.2), rfl⟩⟩
  refine ⟨fun h => (Factors.terms_prime μ c r h).imp fun b => Exists.imp fun d h => ⟨h.1, h.2.1⟩, fun {V} _ _ _ π h w => ?_⟩
  have := Factors.mean_trace μ c r h (f := fun _ => 1) continuous_const w
  simp only [mul_one, integral_const, probReal_univ, one_smul] at this
  rw [← this, average_eq']
  exact ((integral_fun_fst fun τ : WeilGroup.inertia p => LinearMap.trace ℂ V (π (w * τ))).trans (by rw [probReal_univ, one_smul])).symm

theorem map_eq_pow {G M : Type} [Group G] [Monoid M] (T : G →* M) {θ g : G} {k : ℕ} (h : T ((θ ^ k)⁻¹ * g) = 1) : T g = T θ ^ k := by
  rw [← mul_inv_cancel_left (θ ^ k) g, map_mul, h, mul_one, map_pow]

theorem small {A : Multiset ℂ} (h : HasHalfIntegralWeights (p : ℕ) A) : ∀ z ∈ A, z ≠ 0 ∧ ‖z‖ ≤ 1 := fun z hz => by
  obtain ⟨n, e⟩ := h z hz
  have : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.one_le
  exact ⟨norm_pos_iff.1 (e ▸ by positivity), e ▸ Real.rpow_le_one_of_one_le_of_nonpos this (by linarith [n.cast_nonneg (α := ℝ)])⟩

theorem factor {χ : LG p → ℂ} {M : ℂ → ℂ} (h : FactorOf (WeilGroup.Basic p) χ M) : ∃ A B : Multiset ℂ, HasHalfIntegralWeights (p : ℕ) (A + B) ∧
    (∀ s : ℂ, M s = eulerFactorPolynomial B (((p : ℕ) : ℂ) ^ (-s)) / eulerFactorPolynomial A (((p : ℕ) : ℂ) ^ (-s))) ∧
    ∀ (g : LG p) (k : ℕ+), WeilGroup.deg g.1 = (k : ℕ) → mean χ g = (A.map (sp (p : ℕ) k g.2)).sum - (B.map (sp (p : ℕ) k g.2)).sum := by
  have p0 : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
  have p1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
  induction h with
  | zero => exact ⟨0, 0, by simp [HasHalfIntegralWeights], by simp [eulerFactorPolynomial], by simp [mean]⟩
  | add a b h h' =>
    obtain ⟨A, B, h1, h2, h3⟩ := h
    obtain ⟨A', B', k1, k2, k3⟩ := h'
    refine ⟨A + A', B + B', fun z hz => ?_, fun s => by rw [Pi.mul_apply, h2, k2, eul_add, eul_add, div_mul_div_comm], fun g k d => ?_⟩
    · rw [add_add_add_comm, Multiset.mem_add] at hz
      exact hz.elim (h1 z) (k1 z)
    · have := (Factors.class_prime a).1
      have := (Factors.class_prime b).1
      rw [Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add, add_sub_add_comm, ← h3 g k d, ← k3 g k d]
      simp only [mean, average_eq', Pi.add_apply]
      exact integral_add (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)) (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
  | neg _ h =>
    obtain ⟨A, B, h1, h2, h3⟩ := h
    exact ⟨B, A, add_comm A B ▸ h1, fun s => by rw [Pi.inv_apply, h2, inv_div], fun g k d => by rw [← neg_sub, ← h3 g k d]; exact integral_neg _⟩
  | basic h =>
    obtain @⟨V, _, _, _, π, n, θ, hπ, hθ⟩ := h
    let T := π.toInvariants (WeilGroup.inertia p)
    have u : ∀ y ∈ (T θ).charpoly.roots, ‖y‖ = 1 := fun y hy => by
      obtain ⟨v, hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly ..).2 (isRoot_of_mem_roots hy)).exists_hasEigenvector
      have e : ‖y‖ * ‖(v : V)‖ = 1 * ‖(v : V)‖ := by
        rw [← norm_smul, one_mul, ← hπ.1 θ v]
        exact congrArg (fun x : (Representation.invariants _) => ‖(x : V)‖) hv.apply_eq_smul.symm
      exact mul_right_cancel₀ (by simpa using hv.2) e
    have c0 : 0 < ((p : ℕ) : ℝ) ^ (-(n : ℝ) / 2) := by positivity
    have nr : ∀ y ∈ (T θ).charpoly.roots, ‖y * (((p : ℕ) : ℝ) ^ (-(n : ℝ) / 2) : ℝ)‖ = ((p : ℕ) : ℝ) ^ (-(n : ℝ) / 2) := fun y hy => by
      rw [norm_mul, u y hy, one_mul, norm_real, Real.norm_of_nonneg c0.le]
    refine ⟨(T θ).charpoly.roots.map (· * (((p : ℕ) : ℝ) ^ (-(n : ℝ) / 2) : ℝ)), 0, fun z hz => ?_, fun s => ?_, fun g k d => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 (add_zero (_ : Multiset ℂ) ▸ hz)
      exact ⟨n, nr y hy⟩
    · beta_reduce
      rw [det_eq_eul _ (by simp [p0]), neg_add, cpow_add _ _ p0, ofReal_cpow (Nat.cast_nonneg _)]
      simp [T, eulerFactorPolynomial, mul_comm, mul_left_comm, neg_div]
    · obtain ⟨⟨b, hb⟩, e⟩ := Factors.isometry_factor (p := p) (T θ) fun x => hπ.1 θ x
      have t := terms_eq p.2 hb (A := (T θ).charpoly.roots) (B := 0) (fun y hy => (u y (by simpa using hy)).le)
        (fun s hs => by rw [← e s hs, det_eq_eul _ (by simp [p0])]; simp [eulerFactorPolynomial]) k
      have i : (θ ^ (k : ℕ))⁻¹ * g.1 ∈ WeilGroup.inertia p := mem_inertia.2 (by simp [deg_mul, deg_inv, deg_pow, hθ, d])
      have w : T g.1 = T θ ^ (k : ℕ) := map_eq_pow T (LinearMap.ext fun x => Subtype.ext (x.2 ⟨_, i⟩))
      have m := (haar.2 hπ g.1).trans ((congrArg (LinearMap.trace ℂ _) w).trans t)
      rw [Multiset.map_map, Multiset.map_congr rfl (g := fun y : ℂ => y ^ (k : ℕ) * (spinChar n g.2 : ℂ)) fun y hy => by
        rw [Function.comp, sp, nr y hy, mul_div_cancel_right₀ _ (ofReal_ne_zero.2 c0.ne'), Real.logb_rpow (by linarith) p1.ne',
          show -2 * (-(n : ℝ) / 2) = n by ring, Nat.floor_natCast], Multiset.sum_map_mul_right]
      simp only [mean, average_eq', Prod.fst_mul, Prod.snd_mul, mul_one, integral_mul_const] at m ⊢
      rw [m]
      simp [FunctorialLifts₂.ps]

end Mean

theorem s_mean : St_mean := fun p X hX F d β c h0 e => by
  obtain ⟨π, cπ, eπ⟩ := Automorphic.isChar_iff.1 c
  obtain ⟨ρ, hρ, eρ⟩ := FiniteCoverTheory.Completion.exists_isUnitaryRep ⟨π, cπ⟩
  obtain ⟨θ, hθ⟩ := QuaternionForms.Local.deg_surjective (p := p) 1
  obtain ⟨M, hM⟩ := Factors.exists_prime hρ hθ
  rw [show (fun g => LinearMap.trace ℂ _ (ρ g)) = F from funext fun g => (eρ g).symm.trans (eπ g)] at hM
  obtain ⟨A, B, h1, h2, h3⟩ := Mean.factor hM
  obtain ⟨A', B', k1, k2, k3⟩ := hX F M hM
  obtain ⟨b, D, hb, eb⟩ := Mean.haar.1 hM
  obtain rfl : A = β + B := vandermonde_moment_uniqueness.2 _ _ (fun h => by
    rw [add_left_comm, Multiset.mem_add] at h
    exact h.elim h0 fun h => (Mean.small h1 0 h).1 rfl) fun j hj => by
      lift j to ℕ+ using hj
      have := (OnePrime.terms_eq p.2 hb (fun z hz => (Mean.small h1 z hz).2) (fun s hs => (eb s hs).symm.trans (h2 s)) j).symm.trans
        (OnePrime.terms_eq p.2 hb (fun z hz => (k1 z hz).2) (fun s hs => (eb s hs).symm.trans (k2 s hs)) j)
      rw [← k3, e] at this
      exact (sub_eq_iff_eq_add.1 this).trans (FunctorialLifts₂.ps_add ..).symm
  exact ⟨fun z hz => h1 z (by simp [hz]), fun g k d => by simp [h3 g k d]⟩

end GeneralLinearForms.Local
