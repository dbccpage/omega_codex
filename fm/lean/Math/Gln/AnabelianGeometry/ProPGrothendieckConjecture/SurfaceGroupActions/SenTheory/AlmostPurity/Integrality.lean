import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise

theorem fr_mem {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (w : R) (N : Submodule R M) (y : M) :
    y ∈ Ideal.span {w} • N ↔ ∃ z ∈ N, w • z = y := by
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]

theorem fr_loc {R M : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.IsTorsionFree R M]
    (w : R) (hw : Prime w) (hp : IsPrincipalIdealRing (R ⧸ Ideal.span {w})) (h : ∀ (g : R) (y z : M), ¬ w ∣ g → g • y = w • z → ∃ t, w • t = y) :
    ∃ g : R, g - 1 ∈ Ideal.span {w} ∧ ∃ (n : ℕ) (b : Fin n → M) (φ : Fin n → M →ₗ[R] R), ∀ y, g • y = ∑ i, φ i y • b i := by
  set I : Ideal R := Ideal.span {w} with hI
  have hIp : I.IsPrime := (Ideal.span_singleton_prime hw.ne_zero).2 hw
  let Q := M ⧸ I • (⊤ : Submodule R M)
  have : Module.Finite (R ⧸ I) Q := Module.Finite.of_restrictScalars_finite R _ _
  have : Module.IsTorsionFree (R ⧸ I) Q := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r m hm => ?_
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    by_cases hg : w ∣ g
    · exact Or.inl (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 hg))
    · have hm' : g • y ∈ I • (⊤ : Submodule R M) := (Submodule.Quotient.mk_eq_zero _).1 hm
      obtain ⟨z, -, hz⟩ := (fr_mem w _ _).1 hm'
      obtain ⟨t, ht⟩ := h g y z hg hz.symm
      exact Or.inr ((Submodule.Quotient.mk_eq_zero _).2 ((fr_mem w _ _).2 ⟨t, trivial, ht⟩))
  have : Module.Free (R ⧸ I) Q := Module.free_of_finite_type_torsion_free'
  let e := Module.finBasis (R ⧸ I) Q
  choose b hb using fun i => Submodule.Quotient.mk_surjective (I • (⊤ : Submodule R M)) (e i)
  let f := Fintype.linearCombination R b
  have hf : ∀ c, Submodule.Quotient.mk (p := I • (⊤ : Submodule R M)) (f c) = ∑ i, Ideal.Quotient.mk I (c i) • e i := by
    intro c
    rw [← Submodule.mkQ_apply, Fintype.linearCombination_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← hb i]; rfl
  have hinj : Function.Injective f := by
    have hle : LinearMap.ker f ≤ I • LinearMap.ker f := by
      intro c hc
      have hc0 : f c = 0 := hc
      have h1 := hf c
      rw [hc0] at h1
      have h2 := Fintype.linearIndependent_iff.1 e.linearIndependent _ h1.symm
      choose d hd using fun i => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (h2 i))
      have hcd : w • d = c := funext fun i => (hd i).symm
      refine (fr_mem w _ _).2 ⟨d, ?_, hcd⟩
      rw [← hcd, map_smul] at hc0
      exact (smul_eq_zero.1 hc0).resolve_left hw.ne_zero
    obtain ⟨r, hr, hz⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I _ (IsNoetherian.noetherian _) hle
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact hIp.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using hr))
    exact LinearMap.ker_eq_bot.1 (eq_bot_iff.2 fun c hc => (smul_eq_zero.1 (hz c hc)).resolve_left hr0)
  have hsup : (⊤ : Submodule R M) ≤ LinearMap.range f ⊔ I • ⊤ := by
    intro y _
    choose c hc using fun i => Ideal.Quotient.mk_surjective (e.repr (Submodule.Quotient.mk y) i)
    have h1 := hf c
    simp only [hc] at h1
    rw [e.sum_repr] at h1
    have h2 := (Submodule.Quotient.eq _).1 h1.symm
    exact Submodule.mem_sup.2 ⟨f c, ⟨c, rfl⟩, _, h2, by abel⟩
  obtain ⟨g, hg, hle⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup Module.Finite.fg_top le_rfl hsup
  have hm : ∀ y, (g • LinearMap.id : M →ₗ[R] M) y ∈ LinearMap.range f := fun y => hle (Submodule.smul_mem_pointwise_smul y g ⊤ trivial)
  let ψ := (LinearEquiv.ofInjective f hinj).symm.toLinearMap ∘ₗ LinearMap.codRestrict _ _ hm
  refine ⟨g, hg, _, b, fun i => LinearMap.proj i ∘ₗ ψ, fun y => ?_⟩
  have : f (ψ y) = g • y := LinearEquiv.ofInjective_symm_apply f (h := hinj) _
  rw [← this, Fintype.linearCombination_apply]
  rfl

theorem fr_glob {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (h : ∀ m : Ideal R, m.IsMaximal → ∃ g ∉ m, ∃ (n : ℕ) (b : Fin n → M) (φ : Fin n → M →ₗ[R] R), ∀ y, g • y = ∑ i, φ i y • b i) :
    ∃ (n : ℕ) (b : Fin n → M) (φ : Fin n → M →ₗ[R] R), ∀ y, y = ∑ i, φ i y • b i := by
  let S : Set (M →ₗ[R] M) := {u | ∃ (φ : M →ₗ[R] R) (b : M), φ.smulRight b = u}
  let J : Ideal R := (Submodule.span R S).comap (LinearMap.toSpanSingleton R _ LinearMap.id)
  have hJ : J = ⊤ := by
    by_contra hJ
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal J hJ
    obtain ⟨g, hg, n, b, φ, hφ⟩ := h m hm
    refine hg (hle ?_)
    have : LinearMap.toSpanSingleton R _ (LinearMap.id : M →ₗ[R] M) g = ∑ i, (φ i).smulRight (b i) := by
      ext y
      simpa using hφ y
    rw [Submodule.mem_comap, this]
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨_, _, rfl⟩
  obtain ⟨n, c, u, hu⟩ := Submodule.mem_span_set'.1 (Submodule.mem_comap.1 ((Ideal.eq_top_iff_one J).1 hJ))
  choose φ b hb using fun i => (u i).2
  refine ⟨n, b, fun i => c i • φ i, fun y => ?_⟩
  have := LinearMap.congr_fun hu y
  simp only [← hb] at this
  simpa [mul_smul] using this.symm

theorem fr_int {R F L : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field F] [Algebra R F] [IsFractionRing R F] [Field L] [Algebra F L] [Algebra R L]
    [IsScalarTower R F L] [FiniteDimensional F L] (w g : R) (hw : Prime w) (hg : ¬ w ∣ g) (t : L) (h1 : IsIntegral R (w • t)) (h2 : IsIntegral R (g • t)) : IsIntegral R t := by
  have ht : IsIntegral F t := IsIntegral.of_finite F t
  have hinj := IsFractionRing.injective R F
  have key : ∀ r : R, r ≠ 0 → IsIntegral R (r • t) → ∀ i, ∃ a : R, algebraMap R F a = (minpoly F t).coeff i * algebraMap R F (r ^ ((minpoly F t).natDegree - i)) := by
    intro r hr hi i
    have e1 := minpoly.isIntegrallyClosed_eq_field_fractions' F hi
    rw [← algebraMap_smul F r t, IsIntegrallyClosed.minpoly_smul ((map_ne_zero_iff _ hinj).2 hr) ht] at e1
    have e2 := congrArg (fun q => q.coeff i) e1
    simp only [coeff_scaleRoots, coeff_map] at e2
    exact ⟨_, e2.symm.trans (by rw [map_pow])⟩
  have hl : minpoly F t ∈ lifts (algebraMap R F) := by
    refine (lifts_iff_coeff_lifts _).2 fun i => ?_
    obtain ⟨a, ha⟩ := key w hw.ne_zero h1 i
    obtain ⟨b, hb⟩ := key g (by rintro rfl; exact hg (dvd_zero _)) h2 i
    set k := (minpoly F t).natDegree - i
    have e : g ^ k * a = w ^ k * b := hinj (by rw [map_mul, map_mul, ha, hb]; ring)
    obtain ⟨c, hc⟩ : w ^ k ∣ a := hw.pow_dvd_of_dvd_mul_left k (fun hd => hg (hw.dvd_of_dvd_pow hd)) ⟨b, e⟩
    refine ⟨c, mul_right_cancel₀ ((map_ne_zero_iff _ hinj).2 (pow_ne_zero k hw.ne_zero)) ?_⟩
    rw [← ha, hc, map_mul, mul_comm]
  obtain ⟨q, hq, -, hm⟩ := lifts_and_natDegree_eq_and_monic hl (minpoly.monic ht)
  refine ⟨q, hm, ?_⟩
  have := minpoly.aeval F t
  rw [← hq, aeval_map_algebraMap] at this
  exact this

theorem fr_holds : IntegralClosureProjective := by
  intro R F L _ _ _ _ _ _ _ _ _ _ _ _ _ hR
  let B := integralClosure R L
  have : Module.Finite R B := IsIntegralClosure.finite R F L B
  have : Module.IsTorsionFree R L := .trans_faithfulSMul R F L
  have : IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors R)) L := IsIntegralClosure.isLocalization R F L B
  have hinj := IsFractionRing.injective R F
  obtain ⟨n, b, φ, hφ⟩ := fr_glob (R := R) (M := B) fun m hm => by
    obtain ⟨w, hwm, hw, hp⟩ := hR m hm
    obtain ⟨g, hg, hh⟩ := fr_loc (M := B) w hw hp fun g y z hg e => by
      have hw0 : algebraMap R F w ≠ 0 := (map_ne_zero_iff _ hinj).2 hw.ne_zero
      have e1 : ∀ u : L, w • (algebraMap R F w)⁻¹ • u = u := fun u => by
        rw [← algebraMap_smul F w, smul_inv_smul₀ hw0]
      have e2 : g • (y : L) = w • (z : L) := congrArg Subtype.val e
      refine ⟨⟨(algebraMap R F w)⁻¹ • (y : L), fr_int (F := F) w g hw hg _ ?_ ?_⟩, Subtype.ext (e1 _)⟩
      · rw [e1]; exact y.2
      · rw [smul_comm, e2, smul_comm, e1]; exact z.2
    refine ⟨g, fun hgm => hm.ne_top ((Ideal.eq_top_iff_one _).2 ?_), hh⟩
    have := m.sub_mem hgm ((Ideal.span_singleton_le_iff_mem m).2 hwm hg)
    simpa using this
  have dual : ∀ ψ : B →ₗ[R] R, ∃ a : L, ∀ y : B, Algebra.trace F L (y * a) = algebraMap R F (ψ y) := by
    intro ψ
    let Ψ : L →ₗ[F] F := IsLocalizedModule.mapExtendScalars (nonZeroDivisors R) (IsScalarTower.toAlgHom R B L).toLinearMap (Algebra.linearMap R F) F ψ
    refine ⟨((Algebra.traceForm F L).toDual (traceForm_nondegenerate F L)).symm Ψ, fun y => ?_⟩
    rw [mul_comm, ← Algebra.traceForm_apply, LinearMap.BilinForm.apply_toDual_symm_apply]
    exact IsLocalizedModule.map_apply (nonZeroDivisors R) (IsScalarTower.toAlgHom R B L).toLinearMap (Algebra.linearMap R F) ψ y
  obtain ⟨ψ, hψ⟩ : ∃ ψ : B →ₗ[R] R, ψ 1 = 1 := by
    let J : Ideal R := LinearMap.range (LinearMap.applyₗ (R := R) (M₂ := R) (1 : B))
    by_cases hJ : J = ⊤
    · exact (Ideal.eq_top_iff_one J).1 hJ
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal J hJ
    obtain ⟨Q, hQ, hQm⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := B) m
      (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective R B)]; exact bot_le)
    refine absurd ((Ideal.eq_top_iff_one Q).2 ?_) hQ.ne_top
    rw [hφ 1]
    refine Q.sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    have : φ i 1 ∈ Q.comap (algebraMap R B) := hQm ▸ hle ⟨φ i, rfl⟩
    exact Q.mul_mem_right _ this
  choose a ha using dual
  refine ⟨n, fun i => b i, fun i => a (φ i), a ψ, fun i => (b i).2, ?_, ?_, fun y => ?_⟩
  · rintro y hy z (rfl | ⟨i, rfl⟩)
    · exact ⟨_, (ha _ ⟨y, hy⟩).symm⟩
    · exact ⟨_, (ha _ ⟨y, hy⟩).symm⟩
  · simpa [hψ] using ha ψ 1
  · obtain ⟨⟨u, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors R) (IsScalarTower.toAlgHom R B L).toLinearMap y
    have hs' : algebraMap R F s • y = (u : L) := by rw [algebraMap_smul]; exact hs
    have hs0 : algebraMap R F s ≠ 0 := (map_ne_zero_iff _ hinj).2 (nonZeroDivisors.coe_ne_zero s)
    refine smul_right_injective L hs0 ?_
    have e : (u : L) = ∑ i, φ i u • (b i : L) := by
      simpa using congrArg Subtype.val (hφ u)
    show algebraMap R F s • y = algebraMap R F s • _
    rw [Finset.smul_sum, hs', e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_assoc, ← map_smul, ← smul_mul_assoc, hs', ha, algebraMap_smul]
end ProPGrothendieck.SenTheoryCharts
