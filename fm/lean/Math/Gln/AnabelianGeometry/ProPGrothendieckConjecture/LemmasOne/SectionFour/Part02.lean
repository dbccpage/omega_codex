import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionSix.Part05
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part08

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf
open scoped Classical
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' r'' : ℕ} {R : Type} [NormedCommRing R] {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R} (S : Sv P r) (S' : Sv P r') (S'' : Sv P r'')
omit [Fact l.Prime] in
theorem p0_ad {V : Type} [AddCommGroup V] (m m' : ℕ) (a b : V) : l ^ (m + m') • (a + b) = l ^ m' • (l ^ m • a) + l ^ m • (l ^ m' • b) := by
  rw [smul_add, smul_smul, smul_smul, pow_add, mul_comm]
theorem pow_add_smul_smul_eq {V : Type} [AddCommGroup V] [Module ℚ_[l] V] (n m : ℕ) (c : ℚ_[l]) (z : V) : l ^ (n + m) • (c • z) = ((l : ℚ_[l]) ^ n * c) • (l ^ m • z) := by
  rw [← Nat.cast_smul_eq_nsmul ℚ_[l] (l ^ (n + m)), ← Nat.cast_smul_eq_nsmul ℚ_[l] (l ^ m), smul_smul, smul_smul]
  congr 1
  push_cast
  ring
theorem p0_gi {σ : Au l} (hσ : IsIsometryFixingField k σ) (x : S.Z) : S.V.g σ⁻¹ (S.V.g σ x) = x := by
  obtain ⟨hρ0, hρ1, -, hlC, -, -⟩ := heightTwoPeriodRing_norm_bounds P
  have hσ' : IsIsometryFixingField k σ⁻¹ := galoisSubgroup_inv_mem hσ
  have n1 : IsApproximateHom (σ : ℂ_[l] → ℂ_[l]) ρ := nearHom_of_ringHom (σ : ℂ_[l] →+* ℂ_[l]) (fun x => (hσ.1 x).le) hρ0.le
  have n2 : IsApproximateHom ((σ⁻¹ : Au l) : ℂ_[l] → ℂ_[l]) ρ := nearHom_of_ringHom ((σ⁻¹ : Au l) : ℂ_[l] →+* ℂ_[l]) (fun x => (hσ'.1 x).le) hρ0.le
  have h1 := lifts_comp₂ oneUnitNormalForm_holds S.C S.C S.C _ _ hρ0 hρ1 n1 n2 _ _ (S.V.md.2.2.2.2 σ hσ) (S.V.md.2.2.2.2 σ⁻¹ hσ')
  have e : ((σ⁻¹ : Au l) : ℂ_[l] → ℂ_[l]) ∘ (σ : ℂ_[l] → ℂ_[l]) = id := funext fun c => by simp
  rw [e] at h1
  have h3 := lifts_id_id (l := l) oneUnitNormalForm_holds S.C hρ0.le hρ1
  exact DFunLike.congr_fun (lift_unique_of_lf P S.C S.C hlC id (isApproximateHom_id hρ0.le) (fun c _ => by simp [hρ0.le]) h1 h3) x
theorem norm_nsmul_eq_mul (P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R) (N : ℕ) (y : R) : ‖N • y‖ = ‖(N : ℂ_[l])‖ * ‖y‖ := by
  rw [nsmul_eq_mul, ← map_natCast P.al N, (P.cs _).2.2.1 y]
  congr 2
theorem p0_bd : ∃ M : ℝ, ∀ γ (x : S.Z), S.at x 0 ∈ S.C.toCe.G ρ → ‖S.V.lg γ x‖ ≤ M := by
  obtain ⟨K', _, C', ψ, L', hC'ι, hψ, hLo', hlgd⟩ := S.V.hat
  obtain ⟨hρ0, hρ1, hlρ, hlC, hlR, -⟩ := heightTwoPeriodRing_norm_bounds P
  have hl := (Fact.out : l.Prime)
  have hlk : (l : k.1) ≠ 0 := by exact_mod_cast hl.ne_zero
  have hlt : (l : R) * P.al ((l : k.1)⁻¹) = 1 := by
    rw [← map_natCast P.al l, ← map_mul, mul_inv_cancel₀ hlk, map_one]
  have hnl : ∀ y : R, ‖(l : R) * y‖ = ‖y‖ / l := by
    intro y
    rw [← nsmul_eq_mul, norm_nsmul_eq_mul P, PadicSections.G.CyclotomicUniformizerNorm.norm_l]
    field_simp
  have hQl : C'.toCe.IsScaledPrimeInvertible l := ql_of_norm_natCast_mul hL3 C' hl _ hlt hnl
  obtain ⟨-, -, L3', hLo3, hb⟩ := hN3 l K' C'.toCe hQl
  obtain ⟨c, M, hc⟩ := hb ρ hρ1
  refine ⟨M, fun γ x hx => ?_⟩
  have hg := map_mem_smallClasses S.C C' P.s hρ0.le hρ1 P.ul.2.2.2.2.2.2.1 ψ hψ x 0 hx
  obtain ⟨w0, -, hw01, -, hw0x⟩ := (mem_filtration_iff_normalForm C'.toCe ρ hρ0.le _).1 hg
  have hU0 : U1 (1 + w0) := oneUnit_one_add C'.toCe hw01
  have e : L' (C'.toCe.at (ψ x) 0) = L3' (C'.toCe.at (ψ x) 0) := by rw [hw0x, hLo3 _ hU0, hLo' _ hU0]
  rw [hlgd, e]
  exact (boundedLaurent_norm_coeff_le C'.toLr _ _ _).trans (hc _ hg).1
def p0C : Submodule ℚ_[l] (S.Z →ₗ[ℚ_[l]] S'.Z) where
  carrier := {φ | ∃ m : ℕ, ∀ x : S.Z, S.at x 0 ∈ S.C.toCe.G ρ → S'.at (l ^ m • φ x) 0 ∈ S'.C.toCe.G ρ}
  zero_mem' := ⟨0, fun x _ => by rw [LinearMap.zero_apply, smul_zero]; exact zero_mem (S'.C.toCe.G ρ)⟩
  add_mem' := by
    rintro φ φ' ⟨m, h⟩ ⟨m', h'⟩
    refine ⟨m + m', fun x hx => ?_⟩
    have e : l ^ (m + m') • (φ + φ') x = l ^ m' • (l ^ m • φ x) + l ^ m • (l ^ m' • φ' x) := p0_ad m m' (φ x) (φ' x)
    rw [e]
    exact add_mem (nsmul_mem (h x hx) _) (nsmul_mem (h' x hx) _)
  smul_mem' := by
    have key : ∀ (V W : Type) [AddCommMonoid V] [Module ℚ_[l] V] [AddCommMonoid W] [Module ℚ_[l] W] (A : V → Prop) (B : W → Prop),
        (∀ (c : ℚ_[l]) (y : W), ‖c‖ ≤ 1 → B y → B (c • y)) → ∀ (c : ℚ_[l]) (φ : V →ₗ[ℚ_[l]] W),
        (∃ m : ℕ, ∀ x, A x → B (l ^ m • φ x)) → ∃ m : ℕ, ∀ x, A x → B (l ^ m • (c • φ) x) := by
      rintro V W _ _ _ _ A B hB c φ ⟨m, h⟩
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖c‖ (show (1 : ℝ) < l by exact_mod_cast (Fact.out : l.Prime).one_lt)
      refine ⟨n + m, fun x hx => ?_⟩
      have e : l ^ (n + m) • (c • φ) x = ((l : ℚ_[l]) ^ n * c) • (l ^ m • φ x) := by
        rw [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ_[l] (l ^ (n + m)), ← Nat.cast_smul_eq_nsmul ℚ_[l] (l ^ m), smul_smul, smul_smul]
        congr 1
        push_cast
        ring
      rw [e]
      refine hB _ _ ?_ (h x hx)
      rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
      exact (inv_mul_le_iff₀ (pow_pos (by exact_mod_cast (Fact.out : l.Prime).pos) n)).2 (by rw [mul_one]; exact hn.le)
    intro c φ h
    exact @key S.Z S'.Z _ S.md _ S'.md (fun x => S.at x 0 ∈ S.C.toCe.G ρ) (fun y => S'.at y 0 ∈ S'.C.toCe.G ρ) (fun c y => S'.V.md.2.1 c y 0 ρ) c φ h
variable {S S' S''}
theorem mem_boundedMaps_of_continuous {φ : S.Z →ₗ[ℚ_[l]] S'.Z} (h : S.C.toCe.IsRadiusContinuous S'.C.toCe φ.toAddMonoidHom) : φ ∈ p0C S S' := by
  obtain ⟨hρ0, hρ1, -, -, -, -⟩ := heightTwoPeriodRing_norm_bounds P
  obtain ⟨ρ₀, h0, ρ', h', hct⟩ := h
  obtain ⟨m₁, h₁⟩ := primePowerMultiplesShrink_holds l S.K S.C.toCe ρ ρ₀ Fact.out (norm_prime_cover_lt_one S.C) hρ1 h0
  obtain ⟨m₂, h₂⟩ := primePowerMultiplesShrink_holds l S'.K S'.C.toCe ρ' ρ Fact.out (norm_prime_cover_lt_one S'.C) h' hρ0
  refine ⟨m₂ + m₁, fun x hx => ?_⟩
  have a := hct (l ^ m₁ • x) 0 (h₁ _ hx)
  have e : l ^ (m₂ + m₁) • φ x = l ^ m₂ • φ.toAddMonoidHom (l ^ m₁ • x) := by
    rw [map_nsmul, smul_smul, pow_add]; rfl
  rw [e]
  exact h₂ _ a
theorem comp_mem_boundedMaps {φ : S.Z →ₗ[ℚ_[l]] S'.Z} {φ' : S'.Z →ₗ[ℚ_[l]] S''.Z} (h : φ ∈ p0C S S') (h' : φ' ∈ p0C S' S'') : φ' ∘ₗ φ ∈ p0C S S'' := by
  obtain ⟨m, h⟩ := h
  obtain ⟨m', h'⟩ := h'
  refine ⟨m' + m, fun x hx => ?_⟩
  have e : l ^ (m' + m) • (φ' ∘ₗ φ) x = l ^ m' • φ' (l ^ m • φ x) := by
    rw [map_nsmul, smul_smul, pow_add]; rfl
  rw [e]
  exact h' _ (h x hx)
theorem id_mem_boundedMaps : (LinearMap.id : S.Z →ₗ[ℚ_[l]] S.Z) ∈ p0C S S := ⟨0, fun x hx => by simpa using hx⟩
theorem exists_bound_log_comp_on_ball {φ : S.Z →ₗ[ℚ_[l]] S'.Z} (h : φ ∈ p0C S S') (γ : PolarIndex r') : ∃ M : ℝ, ∀ x : S.Z, S.at x 0 ∈ S.C.toCe.G ρ → ‖S'.V.lg γ (φ x)‖ ≤ M := by
  obtain ⟨m, h⟩ := h
  obtain ⟨M, hM⟩ := p0_bd S'
  have hl0 : (l : ℂ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hp : 0 < ‖((l ^ m : ℕ) : ℂ_[l])‖ := by rw [Nat.cast_pow]; exact norm_pos_iff.2 (pow_ne_zero _ hl0)
  refine ⟨M / ‖((l ^ m : ℕ) : ℂ_[l])‖, fun x hx => ?_⟩
  have a := hM γ _ (h x hx)
  rw [map_nsmul, norm_nsmul_eq_mul P] at a
  rwa [le_div_iff₀ hp, mul_comm]
end
end ProPGrothendieck.ProPGrothendieckLemmas
