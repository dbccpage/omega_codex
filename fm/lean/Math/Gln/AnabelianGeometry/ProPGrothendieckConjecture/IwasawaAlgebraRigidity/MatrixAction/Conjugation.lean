import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.MatrixAction.Level

noncomputable section
namespace ProPGrothendieck.FreeQuotientUniqueCurveFinGen
open Multiplicative MulAction ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.RestrictedRamification Matrix Module Filter
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
theorem closedSubgroup_inherits_property [Pf G] {D : Subgroup G} (c : IsClosed (D : Set G)) : Pf D := have := isCompact_iff_compactSpace.1 c.isCompact; {}
def conjContinuousMulEquiv [IsTopologicalGroup G] (g : G) : G ≃ₜ* G := { MulAut.conj g with continuous_toFun := by show Continuous fun u => g * u * g⁻¹; fun_prop, continuous_invFun := by show Continuous fun u => g⁻¹ * u * g; fun_prop }
theorem nz_L1 {G' : Type} [Group G'] [TopologicalSpace G'] (e : G' ≃ₜ* G) {χ : G →* ℤ_[p]ˣ} {h} (l : L1 χ h) : L1 (χ.comp e.toMulEquiv.toMonoidHom) h := by
  have k : ∀ θ : G → ℂ_[p], finrank ℂ_[p] (TwistedContinuousCocycles (θ ∘ e)) = finrank ℂ_[p] (TwistedContinuousCocycles θ) := fun θ => by
    rw [← (LinearEquiv.funCongrLeft ℂ_[p] ℂ_[p] e.toEquiv).finrank_map_eq]
    refine congrArg (fun S : Submodule ℂ_[p] (G' → ℂ_[p]) => finrank ℂ_[p] S) (Submodule.ext fun c => ?_)
    refine ⟨fun a => ⟨c ∘ e.symm, mem_twistedContinuousCocycles_iff.2 ⟨(mem_twistedContinuousCocycles_iff.1 a).1.comp e.symm.continuous, fun u v => by simp [(mem_twistedContinuousCocycles_iff.1 a).2]⟩, funext fun u => congrArg c (e.symm_apply_apply u)⟩, ?_⟩
    rintro ⟨c, a, rfl⟩
    exact mem_twistedContinuousCocycles_iff.2 ⟨(mem_twistedContinuousCocycles_iff.1 a).1.comp e.continuous, fun u v => (congrArg c (map_mul e u v)).trans ((mem_twistedContinuousCocycles_iff.1 a).2 _ _)⟩
  refine ⟨(l.1.image (·.comp e.toMulEquiv.toMonoidHom)).subset fun φ a => ⟨φ.comp e.symm.toMulEquiv.toMonoidHom, IsOpen.preimage e.symm.continuous a, MonoidHom.ext fun u => congrArg φ (e.symm_apply_apply u)⟩,
    l.2.1.elim fun u a => ⟨e.symm u, fun q => a ((congrArg χ (e.apply_symm_apply u)).symm.trans q)⟩, (k (xc χ)).trans l.2.2.1, fun θ a => ?_⟩
  obtain ⟨θ, rfl⟩ : ∃ θ' : G →* ℂ_[p], θ = θ'.comp e.toMulEquiv.toMonoidHom := ⟨θ.comp e.symm.toMulEquiv.toMonoidHom, MonoidHom.ext fun u => congrArg θ (e.symm_apply_apply u).symm⟩
  have := l.2.2.2 θ ⟨by convert a.1.comp_continuous e.symm.continuous using 1; exact funext fun u => congrArg θ (e.apply_symm_apply u).symm, a.2.imp fun _ b => MonoidHom.ext (e.surjective.forall.2 (DFunLike.congr_fun b))⟩
  exact ⟨(k θ).trans this.1, fun n => (k (xc χ * ⇑θ)).trans (this.2 fun q => n (by rw [q, MonoidHom.one_comp]))⟩
def nzE (D H : Subgroup G) : D.subgroupOf H ≃ₜ* H.subgroupOf D where
  toFun u := ⟨⟨u.1.1, u.2⟩, u.1.2⟩
  invFun u := ⟨⟨u.1.1, u.2⟩, u.1.2⟩
  map_mul' _ _ := rfl
theorem nz_lin {n} (b : Fin n → ℂ_[p]) {s : Set (Fin n → ℚ_[p])} (l : (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] ℂ_[p]) (h : ∀ w ∈ s, ∑ i, w i • b i = l w) : ∀ w ∈ Submodule.span ℚ_[p] s, ∑ i, w i • b i = l w :=
  fun _ a => LinearMap.eqOn_span (f := Fintype.linearCombination ℚ_[p] b) h a
theorem nz_ev (hp : p ≠ 2) {n j} {M : Matrix (Fin n) (Fin n) ℚ_[p]} (a : M ^ p ^ (j + 1) = 1) (b : ∑ i ∈ Finset.range p, (M ^ p ^ j) ^ i = 0) (u k) (e : ℚ_[p]) (k0 : 0 < k) (kq : k < p ^ (j + 1)) (h : (M ^ k) *ᵥ u = e • u) : u = 0 := by
  have pp : p.Prime := Fact.out
  by_contra u0
  have it : ∀ m, ((M ^ k) ^ m) *ᵥ u = e ^ m • u := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul, pow_succ]
  have e1 : e ^ p ^ (j + 1) = 1 := smul_left_injective _ u0 ((it _).symm.trans (by rw [← pow_mul, mul_comm, pow_mul, a]; simp))
  have n1 : ‖e‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg e) (pow_pos pp.pos _).ne').1 (by rw [← norm_pow, e1, norm_one])
  have w : PadicInt.mkUnits n1 ^ p ^ (j + 1) = 1 := Units.ext (PadicInt.ext (by rw [Units.val_pow_eq_pow_val, PadicInt.coe_pow]; exact e1))
  obtain rfl : e = 1 := congrArg (·.1.1) (NumberFieldCase₂.padicInt_unit_eq_one_of_isOfFinOrder hp (isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos pp.pos _, w⟩) (by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, ← ZMod.pow_card_pow (n := j + 1) (PadicInt.toZMod _), ← map_pow, ← Units.val_pow_eq_pow_val, w]; simp))
  have pe : ∀ m, Function.IsPeriodicPt (M *ᵥ ·) m u ↔ (M ^ m) *ᵥ u = u := fun m => Eq.congr_left (by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih, pow_succ', mulVec_mulVec])
  have g := ((pe k).2 (h.trans (one_smul _ _))).gcd ((pe _).2 (by rw [a, one_mulVec]))
  obtain ⟨i, l, o⟩ := (Nat.dvd_prime_pow pp).1 (Nat.gcd_dvd_right k (p ^ (j + 1)))
  have d : k.gcd (p ^ (j + 1)) ∣ p ^ j := o ▸ pow_dvd_pow p (Nat.lt_succ_iff.1 ((pow_lt_pow_iff_right₀ pp.one_lt).1 (o ▸ (Nat.gcd_le_left _ k0).trans_lt kq)))
  have := congrArg (· *ᵥ u) b
  simp only [sum_mulVec, ← pow_mul, fun i => (pe _).1 (g.trans_dvd (d.mul_right i)), Finset.sum_const, Finset.card_range, zero_mulVec, ← Nat.cast_smul_eq_nsmul ℚ_[p]] at this
  exact u0 ((smul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 pp.ne_zero))
end ProPGrothendieck.FreeQuotientUniqueCurveFinGen
