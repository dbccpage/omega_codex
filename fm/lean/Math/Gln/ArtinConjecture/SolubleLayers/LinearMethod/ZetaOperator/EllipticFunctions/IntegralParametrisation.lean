import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.Parametrisation
noncomputable section
namespace ArtinSoluble.L.Op.EllipticFunctions.Ser
open PowerSeries WeierstrassTaylor Loc Filter Topology NumberField
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k]

theorem exists_model (Q : Quad p k 𝔈) (s : Bool) : ∃ Λ x c, IsRing (Q.emb s) Λ ∧ Par Q.ι Λ x c := by
  obtain ⟨Λ, R⟩ := exists_isRing Q.rank (σ := Q.emb s) (by cases s; exacts [mt ComplexEmbedding.isReal_conjugate_iff.1 Q.imag, Q.imag])
  obtain ⟨α, D, hα, hD⟩ := exists_nonresidue Q
  obtain ⟨x, c, H⟩ := exists_par (ι := Q.ι) 𝔈 (by have := Q.seven_le; omega)
    ⟨Q.emb s α, D, by simp [← map_pow, hα], hD, R.mul (.of_pow two_pos (hα ▸ isIntegral_algebraMap (x := D)))⟩ (ι_alg Q)
  exact ⟨Λ, x, c, R, H⟩

theorem exists_quot {m : ℕ} (h : ¬ p ∣ m) {b : Q2 p} (hb : ‖b‖ ≤ 1) : ∃ a : Q2 p, ‖a‖ ≤ 1 ∧ m * a = b := by
  have key (K : Type) [NormedField K] (m b : K) (h : ‖m‖ = 1) (hb : ‖b‖ ≤ 1) : ∃ a, ‖a‖ ≤ 1 ∧ m * a = b :=
    ⟨b / m, by simpa [h], mul_div_cancel₀ _ fun e => by simp [e] at h⟩
  have := norm_natCast_eq_one_of_not_dvd₅ h
  generalize (m : Q2 p) = x at this
  exact key (Q2 p) x b this hb

theorem exists_ser (Q : Quad p k 𝔈) (s : Bool) : ∃ c ≠ 0, ∀ m f, IsQuasi Q s m 0 f → ser Q.ι c f ∈ Span p ∧
    ∀ (y : k) (n : ℕ), IsIntegral ℤ ((p : k) ^ n * y) →
      AnalyticAt ℂ f (Q.emb s (m * y)) ∧ Val (tor 𝔈 s (Q.e (m * y))) (ser Q.ι c f) (Q.ι (f (Q.emb s (m * y)))) := by
  obtain ⟨Λ, x, c, R, H⟩ := exists_model Q s
  obtain ⟨b, b0, b1, v⟩ := H.exists_gen R
  refine ⟨e2 s b * c, mul_ne_zero ((map_ne_zero _).2 b0) H.ne, fun m f h => ?_⟩
  have m0 : m ≠ 0 := fun e => h.coprime (by simp [e])
  have ell : IsEll Λ fun w => f (m * w) := ⟨fun z => (h.mero _).comp_analyticAt (g := ((m : ℂ) * ·)) (by fun_prop), fun l hl => by
    obtain ⟨y, i, rfl⟩ := (R l).1 hl
    simpa [mul_add] using Gen.scale (h.per y i) (Nat.cast_ne_zero.2 m0)⟩
  have an (u) (n : Near Q.ι x u) : AnalyticAt ℂ f (m * u) := by
    by_contra a
    obtain ⟨y, e, i⟩ := h.an _ a
    exact ((H.near_iff R).1 (mul_left_cancel₀ (Nat.cast_ne_zero.2 m0) e ▸ n)).elim i
  obtain ⟨mem, val⟩ := H.val ell fun u n => analyticAt_comp_const_mul (an u n)
  obtain ⟨a, ha, e⟩ := exists_quot h.coprime b1
  obtain ⟨g, G⟩ := exists_isMul 𝔈 s ha
  rw [show ser Q.ι (e2 s b * c) f = sb g (ser Q.ι c fun w => f (m * w)) by
    rw [G.ser, ser_scale, ← e, map_mul, map_natCast, map_natCast, mul_assoc]]
  refine ⟨(Subalgebra.mem_comap _ _ _).1 (Span.sb G.mem G.zero mem), fun y n i => ?_⟩
  have near := (H.near_iff R).2 ⟨n, i⟩
  rw [map_mul, map_mul, map_natCast, map_natCast, tor]
  refine ⟨an _ near, (G.val _).sb (SeriesWithCoeffIn.mem_integralSeries_of_coeff_mem G.mem) G.zero (val near ?_)⟩
  rw [smul_smul, ← mul_assoc, mul_comm a, e, mul_comm, ← tor]
  exact v y n i

theorem exists_param (Q : Quad p k 𝔈) (s : Bool) : ∃ Ω ≠ 0, ∀ m f, IsQuasi Q s m 0 f → ∃ g ∈ Span p, Rep Q s Ω (fun _ => f) g := by
  obtain ⟨c, c0, H⟩ := exists_ser Q s
  have per : 𝔈.per s s ≠ 0 := 𝔈.per_ne_zero s s
  refine ⟨-((𝔈.per s s)⁻¹ * c)⁻¹, by simp [c0, per], fun m f h => ⟨_, (H m f h).1, conv (Span.bdd (H m f h).1), ?_⟩⟩
  have m0 : (m : k) ≠ 0 := Nat.cast_ne_zero.2 fun e => h.coprime (by simp [e])
  have it (r : ℕ) : IsQuasi Q s m 0 (iteratedDeriv r f) ∧
      (der 𝔈 s)^[r] (ser Q.ι c f) = ((𝔈.per s s)⁻¹ * c) ^ r • ser Q.ι c (iteratedDeriv r f) := by
    induction r with
    | zero => simpa
    | succ r ih =>
      obtain ⟨q, e⟩ := ih
      rw [iteratedDeriv_succ, Function.iterate_succ_apply', e]
      refine ⟨⟨⟨h.coprime, fun z => (q.mero z).deriv, fun z n => q.an z (mt (·.deriv) n)⟩, fun y i z =>
        (EventuallyEq.nhdsNE_deriv (q.per y i z)).mono fun w e => by simpa [deriv_comp_add_const] using e⟩, ?_⟩
      rw [der, Derivation.map_smul, ser_deriv, smul_mul_assoc, mul_assoc, PowerSeries.mul_inv_cancel _ (by simp [const_deriv]), mul_one]
      module
  have : AddGroup.FG (𝓞 k) := Module.Finite.iff_addGroup_fg.1 inferInstance
  refine ⟨((AddMonoidHom.mulLeft (m : k)).comp (algebraMap (𝓞 k) k).toAddMonoidHom).range,
    ⟨(AddGroup.fg_iff_addSubgroup_fg _).1 inferInstance, fun y => ?_⟩, fun y ⟨n, z, e⟩ => ?_⟩
  · obtain ⟨n, h, i⟩ := exists_den (y / m)
    exact ⟨n, h, ⟨_, i⟩, show m * (n * (y / m)) = _ by rw [nsmul_eq_mul]; field_simp⟩
  have i : IsIntegral ℤ ((p : k) ^ n * (y / m)) := by
    rw [← mul_div_assoc, ← Nat.cast_pow, ← nsmul_eq_mul, ← e]; simpa [m0] using z.isIntegral_coe
  have v (r) := (H m _ (it r).1).2 _ n i
  rw [mul_div_cancel₀ _ m0] at v
  refine ⟨(v 0).1, fun r => ?_⟩
  rw [jet, (it r).2, ev_smul, (v r).2.ev, neg_neg, inv_pow, inv_mul_cancel_left₀ (by simp [c0, per])]

end ArtinSoluble.L.Op.EllipticFunctions.Ser
