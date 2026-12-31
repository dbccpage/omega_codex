import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Conclusion.PowerRootsAtPlace

namespace AbsoluteGrothendieck.W83.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_actsByConstant_of_root {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] {O : ValuationSubring (AlgebraicClosure M)}
    {b : Place (Qb p) M} (hO : O.comap (algebraMap M (AlgebraicClosure M)) = b.1) {t : M} (ht : IsUnif b t)
    {γ : GaM M} (hγ : stabilisesValuationRing O γ) {N : ℕ} (hN : 0 < N) {r s : AlgebraicClosure M}
    (hr : r ^ N = algebraMap M (AlgebraicClosure M) t) (hs : O.valuation s ^ N = O.valuation (r ^ N)) :
    ∃ ζ : Qb p, ζ ^ N = 1 ∧ γ r = algebraMap (Qb p) (AlgebraicClosure M) ζ * r ∧ s ≠ 0 ∧ actsByConstant O γ s ζ := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have hk : ∀ c : Qb p, algebraMap (Qb p) (AlgebraicClosure M) c ∈ O := fun c => by
    rw [IsScalarTower.algebraMap_apply (Qb p) M, ← ValuationSubring.mem_comap, hO]
    exact b.2.1 c
  have h0 : r ^ N ≠ 0 := hr ▸ (map_ne_zero _).mpr ht.1
  have hr0 : r ≠ 0 := fun e => h0 (by rw [e, zero_pow hN.ne'])
  have hv : O.valuation (s / r) = 1 := by
    refine (pow_eq_one_iff_of_nonneg zero_le hN.ne').mp ?_
    rw [map_div₀, div_pow, hs, map_pow, div_self (pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr hr0))]
  obtain ⟨ζ, z1, z2⟩ := exists_root_of_unity_eq_algebraMap p (z := γ r / r) hN (by rw [div_pow, ← map_pow, hr, γ.commutes, ← hr, div_self h0])
  obtain ⟨-, -, -, -, -, -, -, -, h1, -⟩ := stabiliser_action_finite_level hO ht
    (FiniteGaloisIntermediateField.adjoin M ({s / r} : Set (AlgebraicClosure M))).toIntermediateField
  obtain ⟨c, c0, c1⟩ := h1 _ (FiniteGaloisIntermediateField.subset_adjoin _ _ rfl) hv
  have h2 := actsByConstant_mul hk (acts_unit hk hγ c0 c1) (show actsByConstant O γ r ζ by
    unfold actsByConstant congruentToConstant
    rw [z2, sub_self, map_zero]
    exact zero_lt_one)
  rw [div_mul_cancel₀ _ hr0, one_mul] at h2
  exact ⟨ζ, z1, (div_eq_iff hr0).mp z2, fun e => by simp [e] at hv, h2⟩

theorem exists_nat_near_padicInt {F : Type} [Group F] [TopologicalSpace F] {e : Multiplicative ℤ_[p] →* F} (he : Continuous e)
    {N : Subgroup F} (hN : IsOpen (N : Set F)) (h : ℤ_[p]) (k : ℕ) :
    ∃ a : ℕ, e (Multiplicative.ofAdd ((a : ℤ_[p]) - h)) ∈ N ∧ PadicInt.toZModPow k h = (a : ZMod (p ^ k)) := by
  have hp : p.Prime := Fact.out
  have hc : Continuous fun v : ℤ_[p] => e (Multiplicative.ofAdd (v - h)) :=
    he.comp (continuous_ofAdd.comp (by fun_prop))
  obtain ⟨a, ha1, ha2⟩ := PadicInt.denseRange_natCast.exists_mem_open
    ((hN.preimage hc).inter (Metric.isOpen_ball (x := h) (ε := (p : ℝ) ^ (-(k : ℤ)))))
    ⟨h, by simp [N.one_mem], Metric.mem_ball_self (zpow_pos (by exact_mod_cast hp.pos) _)⟩
  refine ⟨a, ha1, ?_⟩
  rw [← map_natCast (PadicInt.toZModPow k), eq_comm, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,
    PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  exact (mem_ball_iff_norm.1 ha2).le

theorem eq_rootOfUnityPadicPow_inv {h : ℤ_[p]ˣ} {k a : ℕ} {ζ : Qb p} (h1 : ζ ^ p ^ k = 1) (h2 : ζ ^ a = algClosureRootOfUnity p k)
    (h3 : PadicInt.toZModPow k (h : ℤ_[p]) = (a : ZMod (p ^ k))) : ζ = rootOfUnityPadicPow₂ p (h⁻¹ : ℤ_[p]ˣ) k := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h4 : a * (PadicInt.toZModPow k ((h⁻¹ : ℤ_[p]ˣ) : ℤ_[p])).val ≡ 1 [MOD p ^ k] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ← h3, ← map_mul, Units.mul_inv, map_one,
      Nat.cast_one]
  rw [rootOfUnityPadicPow₂, ← h2, ← pow_mul, pow_eq_pow_mod _ h1, h4, ← pow_eq_pow_mod _ h1, pow_one]

theorem exists_freeSys_top (X : Ctx p) : ∃ (m : ℕ) (_ : m + 1 = 2 * X.g + X.n) (b : Fin m → (⊤ : Subgroup X.F)),
    FreeSys p ⊤ m b := by
  obtain ⟨H0, F, ρ, g, n, α, β, x, hyp, w01, good⟩ := X
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hyp.2.1.1; omega⟩
  exact ⟨g + g + m, by change _ = 2 * g + (m + 1); omega, _, AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂.iso0_free p hyp.2.1⟩

end
end AbsoluteGrothendieck.W83.En
