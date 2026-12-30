import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
namespace ArtinAllFields.ComplexKTheory.Simp
open TensorProduct

theorem factor_of_divisible {R Q M N : Type} [CommRing R] [IsPrincipalIdealRing R] [AddCommGroup Q] [Module R Q] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (hQ : ∀ a : R, a ≠ 0 → ∀ q : Q, ∃ r, a • r = q) (f : M →ₗ[R] N) (φ : M →ₗ[R] Q)
    (h : ∀ x, f x = 0 → φ x = 0) : ∃ ψ : N →ₗ[R] Q, ∀ x, ψ (f x) = φ x := by
  have B : Module.Baer R Q := fun I g => by
    obtain ⟨a, rfl⟩ := (IsPrincipalIdealRing.principal I).principal
    obtain ⟨r, hr⟩ : ∃ r, a • r = g ⟨a, Submodule.mem_span_singleton_self a⟩ := by
      rcases eq_or_ne a 0 with rfl | ha
      · exact ⟨0, (smul_zero _).trans g.map_zero.symm⟩
      · exact hQ a ha _
    refine ⟨LinearMap.toSpanSingleton R Q r, fun x hx => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [map_smul, LinearMap.toSpanSingleton_apply, hr, ← map_smul]; rfl
  obtain ⟨ψ, hψ⟩ := B.extension_property (f.ker.liftQ f le_rfl) (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
    (f.ker.liftQ φ h)
  exact ⟨ψ, fun x => LinearMap.congr_fun hψ (Submodule.Quotient.mk x)⟩

variable (p : ℕ) [hp : Fact p.Prime] {M N : Type} [AddCommGroup M] [AddCommGroup N]

abbrev Q := ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])

def gen (n : ℕ) : Q p := Submodule.Quotient.mk ((p : ℚ_[p]) ^ n)⁻¹

variable {p}

theorem divisible (a : ℤ_[p]) (ha : a ≠ 0) (q : Q p) : ∃ r, a • r = q := by
  obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  refine ⟨Submodule.Quotient.mk (q / a), ?_⟩
  rw [← Submodule.Quotient.mk_smul]; congr 1
  exact mul_div_cancel₀ q (PadicInt.coe_ne_zero.2 ha)

theorem factor (f : M →+ N) (φ : M →+ Q p) (h : ∀ x, f x = 0 → φ x = 0) : ∃ ψ : N →+ Q p, ∀ x, ψ (f x) = φ x := by
  obtain ⟨ψ, hψ⟩ := factor_of_divisible (R := ℤ) (Q := Q p) (fun a ha q => by
    simpa only [Int.cast_smul_eq_zsmul] using divisible (a : ℤ_[p]) (by exact_mod_cast ha) q) f.toIntLinearMap φ.toIntLinearMap h
  exact ⟨ψ.toAddMonoidHom, hψ⟩

theorem smul_mk_eq_zero (c : ℤ_[p]) (x : ℚ_[p]) : c • (Submodule.Quotient.mk x : Q p) = 0 ↔ ∃ y : ℤ_[p], (y : ℚ_[p]) = c * x := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_one]; rfl

theorem pow_ne (n : ℕ) : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)

theorem smul_gen (c : ℤ_[p]) (n : ℕ) : c • gen p n = 0 ↔ (p : ℤ_[p]) ^ n ∣ c := by
  rw [gen, smul_mk_eq_zero]
  refine exists_congr fun y => ?_
  rw [eq_mul_inv_iff_mul_eq₀ (pow_ne n), eq_comm, mul_comm]
  exact ⟨fun h => PadicInt.ext (by simpa using h), fun h => by simp [h]⟩

theorem exists_smul_gen {q : Q p} {n : ℕ} (h : (p : ℤ_[p]) ^ n • q = 0) : ∃ c : ℤ_[p], c • gen p n = q := by
  obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨y, hy⟩ := (smul_mk_eq_zero _ _).1 h
  refine ⟨y, ?_⟩
  rw [gen, ← Submodule.Quotient.mk_smul]; congr 1
  change (y : ℚ_[p]) * _ = _
  rw [mul_inv_eq_iff_eq_mul₀ (pow_ne n), hy]; simp [mul_comm]

theorem torsion (q : Q p) : ∀ᶠ n : ℕ in .atTop, (p : ℤ_[p]) ^ n • q = 0 := by
  obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).mul_const q).norm
  filter_upwards [this.eventually_le_const (u := 1) (by simp)] with n hn
  exact (smul_mk_eq_zero _ _).2 ⟨⟨_, hn⟩, by simp⟩

theorem torsion_hom [Module.Finite ℤ M] (φ : M →+ Q p) : ∃ n : ℕ, p ^ n • φ = 0 := by
  obtain ⟨k, s, hs⟩ := Module.Finite.exists_fin (R := ℤ) (M := M)
  obtain ⟨n, hn⟩ := (Filter.eventually_all.2 fun i => torsion (φ (s i))).exists
  refine ⟨n, AddMonoidHom.toIntLinearMap_injective (LinearMap.ext_on_range hs fun i => ?_)⟩
  have := hn i
  rwa [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at this

theorem exists_scalar (φ : Q p →ₗ[ℤ_[p]] Q p) : ∃ c : ℤ_[p], ∀ q, φ q = c • q := by
  have (n : ℕ) : ∃ c : ℤ_[p], ∀ q : Q p, (p : ℤ_[p]) ^ n • q = 0 → φ q = c • q := by
    obtain ⟨c, hc⟩ := exists_smul_gen (q := φ (gen p n)) (n := n) (by rw [← map_smul, (smul_gen _ _).2 dvd_rfl, map_zero])
    refine ⟨c, fun q hq => ?_⟩
    obtain ⟨d, rfl⟩ := exists_smul_gen hq
    rw [map_smul, ← hc, smul_comm]
  choose c hc using this
  have e (n : ℕ) (a b : ℤ_[p]) : a ≡ b [SMOD (IsLocalRing.maximalIdeal ℤ_[p] ^ n • ⊤ : Submodule ℤ_[p] ℤ_[p])] ↔ (p : ℤ_[p]) ^ n ∣ a - b := by
    simp [SModEq.sub_mem, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := IsLocalRing.maximalIdeal ℤ_[p]) c fun {m n} h => by
    rw [e, ← smul_gen, sub_smul, ← hc m _ ((smul_gen _ _).2 dvd_rfl), ← hc n _ ((smul_gen _ _).2 (pow_dvd_pow _ h)), sub_self]
  refine ⟨L, fun q => ?_⟩
  obtain ⟨n, hn⟩ := (torsion q).exists
  obtain ⟨d, hd⟩ := (e _ _ _).1 (hL n)
  rw [hc n q hn, ← sub_eq_zero, ← sub_smul, hd, mul_comm, mul_smul, hn, smul_zero]

theorem cogenerator [Module ℤ_[p] N] {x : N} (hx : x ≠ 0) : ∃ φ : N →ₗ[ℤ_[p]] Q p, φ x ≠ 0 := by
  obtain ⟨ψ, hψ⟩ := factor_of_divisible divisible (LinearMap.toSpanSingleton ℤ_[p] N x) (LinearMap.toSpanSingleton ℤ_[p] _ (gen p 1))
    fun c hc => (smul_gen c 1).2 (by
      rw [pow_one, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p]
      exact fun h : IsUnit c => hx (h.smul_eq_zero.1 hc))
  refine ⟨ψ, fun h => (PadicInt.prime_p (p := p)).not_dvd_one ?_⟩
  simpa using (smul_gen (1 : ℤ_[p]) 1).1 (by simpa [h] using (hψ 1).symm)

variable (p M) in
def bidual : ℤ_[p] ⊗[ℤ] M →ₗ[ℤ_[p]] (M →+ Q p) →ₗ[ℤ_[p]] Q p :=
  LinearMap.liftBaseChange ℤ_[p] (AddMonoidHom.toIntLinearMap
    (AddMonoidHom.mk' (fun x => (⟨⟨fun φ => φ x, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : (M →+ Q p) →ₗ[ℤ_[p]] Q p))
      fun x y => LinearMap.ext fun φ => φ.map_add x y))

@[simp] theorem bidual_tmul (c : ℤ_[p]) (x : M) (φ : M →+ Q p) : bidual p M (c ⊗ₜ x) φ = c • φ x := rfl

theorem bidual_bijective [Module.Finite ℤ M] : Function.Bijective (bidual p M) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x h => by_contra fun hx => ?_, fun Φ => ?_⟩
  · obtain ⟨φ, hφ⟩ := cogenerator (p := p) hx
    have (y : _) : φ y = bidual p M y (φ.toAddMonoidHom.comp (TensorProduct.mk ℤ ℤ_[p] M 1).toAddMonoidHom) := by
      induction y with
      | zero => simp
      | tmul c m => simp [← map_smul, smul_tmul']
      | add a b ha hb => simp [ha, hb]
    exact hφ (by rw [this, h]; rfl)
  · obtain ⟨k, s, hs⟩ := Module.Finite.exists_fin (R := ℤ) (M := M)
    obtain ⟨ψ, hψ⟩ := factor_of_divisible divisible
      (⟨⟨fun φ i => φ (s i), fun _ _ => rfl⟩, fun _ _ => rfl⟩ : (M →+ Q p) →ₗ[ℤ_[p]] Fin k → Q p) Φ fun φ h => by
        rw [show φ = 0 from AddMonoidHom.toIntLinearMap_injective (LinearMap.ext_on_range hs (congrFun h)), map_zero]
    choose c hc using fun i => exists_scalar (ψ ∘ₗ LinearMap.single ℤ_[p] (fun _ => Q p) i)
    refine ⟨∑ i, c i ⊗ₜ s i, LinearMap.ext fun φ => ?_⟩
    simp only [map_sum, LinearMap.sum_apply, bidual_tmul, ← hc, ← hψ, LinearMap.comp_apply]
    rw [← map_sum]; congr 1
    exact Finset.univ_sum_single _

end ArtinAllFields.ComplexKTheory.Simp
