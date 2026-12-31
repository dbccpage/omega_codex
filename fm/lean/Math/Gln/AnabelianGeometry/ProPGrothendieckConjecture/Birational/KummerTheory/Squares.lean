import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.RootFixingStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
theorem wp_one {Ω : Type} [Field Ω] (W : ValuationSubring Ω) (a : Ω) : W.valuation a = 1 ↔ a ≠ 0 ∧ a ∈ W ∧ a⁻¹ ∈ W := by
  rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_inv₀]
  refine ⟨fun h => ⟨fun e => by simp [e] at h, h.le, by simp [h]⟩, fun ⟨a0, b, c⟩ => b.antisymm ?_⟩
  rwa [inv_le_one₀ (zero_lt_iff.2 (by simpa using a0))] at c
theorem wp_sq {l : ℕ} {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (y : Ω ≃ₐ[F] Ω) (a : Ω) : IterateFixesPowerRoots l ⇑(y ^ 2) a ↔ IterateFixesPowerRoots l y a := by
  have e : ∀ m, (⇑(y ^ 2))^[m] = (⇑y)^[2 * m] := fun m => by rw [Function.iterate_mul, sq]; rfl
  refine ⟨fun ⟨m, m0, h⟩ => ⟨2 * m, by omega, e m ▸ h⟩, fun ⟨m, m0, h⟩ => ⟨m, m0, fun n b o => ?_⟩⟩
  rw [e, two_mul, Function.iterate_add_apply, h n b o, h n b o]
theorem wp_of (_hy : RootFixingSubgroupProperties) (va : FrameValuationStatement) (kp : ProLRootFixingOverClosedSubfield) (t1 : T1) (t2 : T2) : PadicValuationGroupStatement := by
  intro p _ F Ω _ _ _ _ _ _ _ _ j D S y fr
  have pp : p.Prime := Fact.out
  obtain ⟨c1, c2, -, W, gr, ke, w1, -⟩ := va p F Ω j D S y fr
  have := IsAlgClosure.isAlgClosed F (K := Ω)
  let ι : PadicAlgCl p →ₐ[ℚ_[p]] Ω := IsAlgClosed.lift
  have rg : ∀ c, IsAlgebraic ℚ_[p] c → ∃ a, ι a = c := fun c h => h.isIntegral.mem_range_algHom_of_minpoly_splits (IsAlgClosed.splits _) ι
  let V := (Valued.v : Valuation (PadicAlgCl p) NNReal).valuationSubring
  have mV : ∀ x, x ∈ V ↔ ‖x‖ ≤ 1 := fun x => Iff.rfl
  have np : ‖(p : PadicAlgCl p)‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one
  have v1 : V.valuation p < 1 := (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one.1 np
  have lu : ∀ a ≠ 0, IsUnitAwayFromPrime p V a := fun a a0 => by
    have k : ∀ x : PadicAlgCl p, ∀ᶠ N : ℕ in Filter.atTop, (p : PadicAlgCl p) ^ N * x ∈ V := fun x => by
      have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one np).mul_const x).norm
      rw [zero_mul, norm_zero] at this
      exact (this.eventually (ge_mem_nhds one_pos)).mono fun _ o => (mV _).2 o
    obtain ⟨N, h⟩ := ((k a).and (k a⁻¹)).exists
    exact ⟨N, h.1, h.2, a0⟩
  let W' := W.comap (ι : PadicAlgCl p →+* Ω)
  have u : ∀ a, W'.valuation a = 1 ↔ W.valuation (ι a) = 1 := fun a => by
    rw [wp_one, wp_one, ← map_inv₀, map_ne_zero]; rfl
  have w2 : W'.valuation p = 1 := (u _).2 (by rwa [map_natCast])
  have res : ∀ g : Ω ≃ₐ[F] Ω, FixesPowerRootsOfUnity p g → ∃ σ : PadicAlgCl p ≃+* PadicAlgCl p, (∀ x, ι (σ x) = g (ι x)) ∧ HasFiniteOrbits σ ∧ FixesPowerRootsOfUnity p σ ∧ PreservesValuationSubring₂ V σ ∧ ∀ a, IterateFixesPowerRoots p σ a ↔ IterateFixesPowerRoots p g (ι a) := fun g c => by
    let _ := ι.toAlgebra
    have := IsScalarTower.of_algHom ι
    obtain ⟨σ, h⟩ : ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, ∀ x, ι (σ x) = g (ι x) := ⟨_, (g.restrictScalars ℚ_[p]).restrictNormal_commutes _⟩
    have it : ∀ m x, ι (σ^[m] x) = g^[m] (ι x) := fun m => Function.Semiconj.iterate_right h m
    refine ⟨σ, h, fun a => ?_, fun n z o => ι.injective ((h z).trans (c n _ (by rw [← map_pow, o, map_one]))), fun x => ?_, fun a => exists_congr fun m => and_congr_right fun _ =>
      ⟨fun k n b o => ?_, fun k n b o => ι.injective ((it m b).trans (k n _ (by rw [← map_pow, o])))⟩⟩
    · have i := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) a
      obtain ⟨m, n, lt, e⟩ := ((minpoly ℚ_[p] a).rootSet_finite (PadicAlgCl p)).exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => (σ ^ n) a) fun n =>
        Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero i, by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩
      refine ⟨n - m, by omega, Function.iterate_cancel σ.injective ?_⟩
      simp only [AlgEquiv.coe_pow] at e
      exact e.symm
    · rw [mV, mV]
      exact iff_of_eq (congrArg (· ≤ 1) (spectralNorm_eq_of_equiv σ x).symm)
    · obtain ⟨b, rfl⟩ := rg b (IsAlgebraic.of_pow (pow_pos pp.pos n) (o ▸ (Algebra.IsAlgebraic.isAlgebraic a).algHom ι))
      exact (it m b).symm.trans (congrArg ι (k n b (ι.injective (by rw [map_pow]; exact o))))
  refine ⟨fun c h i => ?_, or_iff_not_imp_right.2 fun n g m c h => ?_⟩
  · obtain ⟨a, rfl⟩ := rg c h
    obtain ⟨σ, -, s1, s2, s3, s4⟩ := res _ (c1 i)
    rcases eq_or_ne a 0 with rfl | a0
    · exact ⟨1, one_pos, fun n b o => by rw [(pow_eq_zero_iff (pow_pos pp.pos n).ne').1 (o.trans (map_zero _))]; exact map_zero _⟩
    exact (wp_sq _ _).1 ((s4 a).1 (t1 p _ σ V s1 s2 s3 v1 W' (fun b o => (s4 b).2 ((wp_sq _ _).2 (gr.1 _ ((u b).1 o) i))) w2 a (lu a a0)))
  obtain ⟨σ, s0, s1, s2, s3, s4⟩ := res g (c2 g m)
  have : IsAlgClosed (ι : PadicAlgCl p →+* Ω).fieldRange := .of_ringEquiv _ _ (ι : PadicAlgCl p →+* Ω).rangeRestrictFieldEquiv
  refine kp p F Ω (ι : PadicAlgCl p →+* Ω).fieldRange g (fr.sub.2.2.2 g m).1 (c2 g m) ?_ c (rg c h)
  rintro _ ⟨a, rfl⟩
  refine ⟨⟨_, s0 a⟩, (s4 a).1 (t2 p _ σ V s1 s2 s3 v1 lu W' (fun x => (iff_of_eq (congrArg (· ∈ W) (s0 x))).trans (ke g (fr.sub.1 m) _)) (fun e => n fun U o c h => ?_) w2 a)⟩
  obtain ⟨b, rfl⟩ := rg c h
  exact gr.unique o ▸ e.ge trivial
end ProPGrothendieck.Birational₂
