import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Completions
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace MoretBaillyTheory.LocalFieldEmbeddings

def Int' (P : Ideal Zb) (x : Qb) : Prop := ∃ a b : Zb, b ∉ P ∧ x * b = a

theorem int_or_inv (P : Ideal Zb) [P.IsMaximal] (x : Qb) : Int' P x ∨ Int' P x⁻¹ := by
  let F : Fld := IntermediateField.adjoin ℚ {x}
  have : FiniteDimensional ℚ F :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : NumberField F := nf F
  let v := placeUnderMaximalIdeal₃ F P
  have key : ∀ y : F, v.valuation F y ≤ 1 → Int' P (y : Qb) := fun y hy => by
    obtain ⟨n, ⟨d, hd⟩, e⟩ := v.exists_primeCompl_mul_eq_of_integer y hy
    refine ⟨algebraMap (𝓞 F) Zb n, algebraMap (𝓞 F) Zb d, fun h => hd h, ?_⟩
    have := congrArg (fun z : F => (z : Qb)) e
    simpa [coe_alg] using this
  let x' : F := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩
  rcases le_total (v.valuation F x') 1 with h | h
  · exact Or.inl (key x' h)
  · right
    have h' : v.valuation F x'⁻¹ ≤ 1 := by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ h
    simpa [x'] using key _ h'

def InLocalMaximalIdeal (P : Ideal Zb) (x : Qb) : Prop := ∃ a b : Zb, a ∈ P ∧ b ∉ P ∧ x * b = a

theorem lt_one_iff_inLocalMaximalIdeal {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation Qb Γ) {P : Ideal Zb}
    [P.IsMaximal] (hz : ∀ a : Zb, w a ≤ 1 ∧ (a ∈ P ↔ w a < 1)) (x : Qb) : w x < 1 ↔ InLocalMaximalIdeal P x := by
  have h1 : ∀ b : Zb, b ∉ P → w b = 1 := fun b hb =>
    le_antisymm (hz b).1 (not_lt.1 fun h => hb ((hz b).2.2 h))
  constructor
  · intro hx
    by_cases x0 : x = 0
    · exact ⟨0, 1, P.zero_mem, (Ideal.ne_top_iff_one _).1 ‹P.IsMaximal›.ne_top, by simp [x0]⟩
    rcases int_or_inv P x with ⟨a, b, hb, e⟩ | ⟨a, b, hb, e⟩
    · refine ⟨a, b, (hz a).2.2 ?_, hb, e⟩
      rw [← e, map_mul, h1 b hb, mul_one]; exact hx
    · exfalso
      have e' : (b : Qb) = x * a := by rw [← e]; field_simp
      have := h1 b hb
      rw [e', map_mul] at this
      exact (mul_lt_one_of_nonneg_of_lt_one_left zero_le hx (hz a).1).ne this
  · rintro ⟨a, b, ha, hb, e⟩
    have := (hz a).2.1 ha
    rwa [← e, map_mul, h1 b hb, mul_one] at this

theorem inLocalMaximalIdeal_smul {P : Ideal Zb} (g : G) {x : Qb} (h : InLocalMaximalIdeal P x) : InLocalMaximalIdeal (g • P) (g x) := by
  obtain ⟨a, b, ha, hb, e⟩ := h
  refine ⟨g • a, g • b, Ideal.smul_mem_pointwise_smul_iff.2 ha, fun h => hb ?_, ?_⟩
  · rwa [Ideal.smul_mem_pointwise_smul_iff] at h
  · rw [coe_smul, coe_smul, ← map_mul, e]

theorem ext_gal {Ω : Type} [Field Ω] [CharZero Ω] (φ ψ : Qb →+* Ω) : ∃ g : G, ∀ z, ψ z = φ (g z) := by
  let : Algebra Qb Ω := φ.toAlgebra
  let ψ' : Qb →ₐ[ℚ] Ω := ψ.toRatAlgHom
  refine ⟨ψ'.restrictNormal' Qb, fun z => ?_⟩
  have := ψ'.restrictNormal_commutes Qb z
  exact this.symm

theorem ext_emb (K : Fld) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (r : K →+* Ω) :
    ∃ j : Qb →+* Ω, ∀ a : K, j a = r a := by
  let : Algebra K Ω := r.toAlgebra
  have : Algebra.IsAlgebraic K Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  exact ⟨(IsAlgClosed.lift : Qb →ₐ[K] Ω).toRingHom, fun a => (IsAlgClosed.lift : Qb →ₐ[K] Ω).commutes a⟩

end MoretBaillyTheory.LocalFieldEmbeddings
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Pointwise NNReal
noncomputable section
namespace MoretBaillyTheory.LocalFieldEmbeddings

theorem wa {F : Type} [Field F] {ι : Type} [Finite ι] (k : ι → Type) [∀ i, NormedField (k i)]
    [∀ i, Algebra F (k i)] (hd : ∀ i, DenseRange (algebraMap F (k i)))
    (hn : ∀ i, ∃ a : F, 1 < ‖algebraMap F (k i) a‖)
    (hp : Pairwise fun i j => ∃ a : F, ¬ (‖algebraMap F (k i) a‖ < 1 ↔ ‖algebraMap F (k j) a‖ < 1)) :
    DenseRange (fun (a : F) i => algebraMap F (k i) a) := by
  let v : ∀ i, AbsoluteValue F ℝ := fun i =>
    { toFun := fun a => ‖algebraMap F (k i) a‖
      map_mul' := fun a b => by simp [norm_mul]
      nonneg' := fun _ => norm_nonneg _
      eq_zero' := fun _ => by simp
      add_le' := fun a b => by simpa using norm_add_le _ _ }
  have hv : ∀ i a, v i a = ‖algebraMap F (k i) a‖ := fun _ _ => rfl
  have h := AbsoluteValue.denseRange_algebraMap_pi (v := v) (fun i => by
      obtain ⟨a, ha⟩ := hn i
      refine ⟨a, fun h0 => ?_, fun h1 => ?_⟩
      · rw [h0, map_zero, norm_zero] at ha; linarith
      · rw [hv] at h1; linarith)
    (fun i j hij h => by
      obtain ⟨a, h1⟩ := hp hij
      exact h1 (AbsoluteValue.isEquiv_iff_lt_one_iff.1 h a))
  let f : ∀ i, WithAbs (v i) → k i := fun i x => algebraMap F (k i) x.ofAbs
  have fc : ∀ i, Continuous (f i) := fun i => by
    let f' : WithAbs (v i) →+* k i := (algebraMap F (k i)).comp (WithAbs.equiv (v i)).toRingHom
    have : Isometry f' := AddMonoidHomClass.isometry_of_norm f' fun x => rfl
    exact this.continuous
  have fd : ∀ i, DenseRange (f i) := fun i => (hd i).mono (by
    rintro _ ⟨a, rfl⟩; exact ⟨WithAbs.toAbs (v i) a, rfl⟩)
  have hc : Continuous (Pi.map f) := continuous_pi fun i => (fc i).comp (continuous_apply i)
  exact (DenseRange.piMap fd).comp h hc

theorem spec (k : Type) [NontriviallyNormedField k] [CompleteSpace k] [IsUltrametricDist k] :
    ∃ V : Valuation (AlgebraicClosure k) ℝ≥0, (∀ p, V (algebraMap k _ p) = ‖p‖₊) ∧
      ∀ (τ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) x, V (τ x) = V x := by
  let := spectralNorm.normedField k (AlgebraicClosure k)
  have : IsUltrametricDist (AlgebraicClosure k) :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm
  refine ⟨NormedField.valuation, fun p => ?_, fun τ x => ?_⟩
  · ext; exact spectralNorm_extends p
  · ext; exact (spectralNorm_eq_of_equiv τ x).symm

theorem int_le {Ω : Type} [Field Ω] (V : Valuation Ω ℝ≥0) (j : Qb →+* Ω) (a : Zb) : V (j a) ≤ 1 := by
  have h : IsIntegral ℤ (j a) := a.2.map j.toIntAlgHom
  have h' : IsIntegral V.integer (j a) := h.tower_top
  exact (Valuation.integer.integers V).mem_of_integral h'

end MoretBaillyTheory.LocalFieldEmbeddings
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule
open scoped Classical Pointwise NNReal
noncomputable section
namespace MoretBaillyTheory.LocalFieldEmbeddings
section
variable (F : Fld) {k : Type} [NontriviallyNormedField k] [Algebra F k] {Ω : Type} [Field Ω] [Algebra k Ω]
  (V : Valuation Ω ℝ≥0) (j : Qb →+* Ω)

theorem fix_of_rat (hd : DenseRange (algebraMap F k)) (hV : ∀ p, V (algebraMap k Ω p) = ‖p‖₊)
    (cm : ∀ a : F, j a = algebraMap k Ω (algebraMap F k a)) {g : G} (hg : g ∈ Gal F)
    (hgw : ∀ x, V (j (g x)) < 1 ↔ V (j x) < 1) {z : Qb} {p : k} (hz : j z = algebraMap k Ω p) :
    g z = z := by
  by_contra hne
  have hD : 0 < (V (j (g z - z)) : ℝ) := by
    have : j (g z - z) ≠ 0 := by rw [map_ne_zero_iff _ j.injective]; exact sub_ne_zero.2 hne
    exact_mod_cast (pos_iff_ne_zero.2 ((V.ne_zero_iff).2 this))
  obtain ⟨q, hq0, hqD⟩ := NormedField.exists_norm_lt k hD
  obtain ⟨c, hc0, hcD⟩ := hd.exists_mem_open ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)) ⟨q, hq0, hqD⟩
  obtain ⟨a, ha⟩ := hd.exists_mem_open (Metric.isOpen_ball (x := p) (ε := ‖algebraMap F k c‖))
    ⟨p, Metric.mem_ball_self hc0⟩
  have Vc : V (j c) = ‖algebraMap F k c‖₊ := by rw [cm, hV]
  have Vjc : 0 < V (j c) := by
    rw [Vc]; exact_mod_cast hc0
  have h1 : V (j (z - a)) < V (j c) := by
    rw [map_sub, hz, cm, ← map_sub, hV, Vc, ← NNReal.coe_lt_coe, coe_nnnorm, coe_nnnorm,
      ← dist_eq_norm, dist_comm]
    exact ha
  have h2 : V (j ((z - a) / c)) < 1 := by rw [map_div₀, map_div₀, div_lt_one Vjc]; exact h1
  have h3 := (hgw _).2 h2
  have ga : g (a : Qb) = a := mem_Gal.1 hg _ a.2
  have gc : g (c : Qb) = c := mem_Gal.1 hg _ c.2
  rw [map_div₀, map_sub, ga, gc, map_div₀, map_div₀, div_lt_one Vjc] at h3
  have h4 : V (j (g z - z)) < V (j c) := by
    have e : g z - z = (g z - a) - (z - a) := by ring
    rw [e, map_sub j (g z - a)]
    exact lt_of_le_of_lt (V.map_sub _ _) (max_lt h3 h1)
  have : (V (j (g z - z)) : ℝ) < ‖algebraMap F k c‖ := by
    rw [← coe_nnnorm, ← Vc]; exact_mod_cast h4
  exact lt_irrefl _ (this.trans hcD)

theorem gen [CharZero Ω] [IsGalois k Ω] (hd : DenseRange (algebraMap F k))
    (hV : ∀ p, V (algebraMap k Ω p) = ‖p‖₊) (hτ : ∀ (τ : Ω ≃ₐ[k] Ω) x, V (τ x) = V x)
    (cm : ∀ a : F, j a = algebraMap k Ω (algebraMap F k a)) (P : Ideal Zb) [P.IsMaximal]
    (hP : ∀ a : Zb, a ∈ P ↔ V (j a) < 1) :
    (∀ z, j z ∈ Set.range (algebraMap k Ω) ↔ ∀ g ∈ AutomorphyLiftingStatement.loc F P, g z = z) ∧
    ∀ O, IsValuationRingOf O P → ∀ z p, j z = algebraMap k Ω p → (O.valuation z < 1 ↔ ‖p‖ < 1) := by
  have hz : ∀ a : Zb, V.comap j a ≤ 1 ∧ (a ∈ P ↔ V.comap j a < 1) := fun a =>
    ⟨int_le V j a, hP a⟩
  have hsm : ∀ x, V (j x) < 1 ↔ InLocalMaximalIdeal P x := fun x => lt_one_iff_inLocalMaximalIdeal (V.comap j) hz x
  refine ⟨fun z => ⟨?_, fun h => ?_⟩, fun O hO z p e => ?_⟩
  · rintro ⟨p, hp⟩ g hg
    rw [AutomorphyLiftingStatement.loc, Subgroup.mem_inf] at hg
    have hP' : g • P = P := mem_Dec.1 hg.1
    have hP'' : g⁻¹ • P = P := mem_Dec.1 (inv_mem hg.1)
    refine fix_of_rat F V j hd hV cm hg.2 (fun x => ?_) hp.symm
    rw [hsm, hsm]
    refine ⟨fun h => ?_, fun h => hP' ▸ inLocalMaximalIdeal_smul g h⟩
    have := inLocalMaximalIdeal_smul g⁻¹ h
    rwa [hP'', AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply] at this
  · rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro τ
    obtain ⟨g, hg⟩ := ext_gal j (τ.toRingHom.comp j)
    have hg' : ∀ x, τ (j x) = j (g x) := hg
    have gF : g ∈ Gal F := mem_Gal.2 fun x hx => j.injective (by
      rw [← hg', show x = ((⟨x, hx⟩ : F) : Qb) from rfl, cm, AlgEquiv.commutes])
    have gD : g ∈ Dec P := mem_Dec_of fun a => by
      rw [hP, hP, coe_smul, ← hg', hτ]
    rw [hg', h g (Subgroup.mem_inf.2 ⟨gD, gF⟩)]
  · have hzO : ∀ a : Zb, O.valuation a ≤ 1 ∧ (a ∈ P ↔ O.valuation a < 1) := fun a =>
      ⟨(O.valuation_le_one_iff _).2 (hO a).1, (hO a).2⟩
    rw [lt_one_iff_inLocalMaximalIdeal O.valuation hzO, ← hsm, e, hV, ← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]
end
end MoretBaillyTheory.LocalFieldEmbeddings
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule ComplexConjugate
open scoped Classical Pointwise
noncomputable section
namespace MoretBaillyTheory.LocalFieldEmbeddings

theorem realLoc (F : Fld) (w : InfinitePlace F) (hw : w.IsReal) :
    ∃ (x : LF F) (c : G), DenseRange (algebraMap F x.k) ∧ (∀ a : F, ‖algebraMap F x.k a‖ = w a) ∧
      IsComplexConjugation₄ c ∧ c ∈ Gal F ∧ (∀ z, c z = z → x.Rat z) ∧
      ∀ Φ : Qb →+* ℂ, (∀ a : F, Φ a = w.embedding a) → ∀ z, (∀ g ∈ Gal F, x.Rat (g z)) →
        conj (Φ z) = Φ z := by
  let : Algebra F ℝ := (InfinitePlace.embedding_of_isReal hw).toAlgebra
  have hr : ∀ a : F, algebraMap F ℝ a = InfinitePlace.embedding_of_isReal hw a := fun _ => rfl
  obtain ⟨j, hj⟩ := ext_emb F w.embedding
  have cm : ∀ a : F, j a = algebraMap ℝ ℂ (algebraMap F ℝ a) := fun a => by
    rw [hj, hr, Complex.coe_algebraMap, InfinitePlace.embedding_of_isReal_apply]
  have real : ∀ u : ℂ, u ∈ Set.range (algebraMap ℝ ℂ) ↔ conj u = u := fun u => by
    rw [Complex.conj_eq_iff_re]
    exact ⟨fun ⟨r, e⟩ => by rw [← e]; simp, fun e => ⟨u.re, e⟩⟩
  have hd : DenseRange (algebraMap F ℝ) := Rat.denseRange_cast.mono (by
    rintro _ ⟨q, rfl⟩; exact ⟨(q : F), map_ratCast _ q⟩)
  obtain ⟨c, hc⟩ := ext_gal j ((starRingEnd ℂ).comp j)
  have hc' : ∀ z, conj (j z) = j (c z) := hc
  have gal : ∀ g : G, (∀ a : F, j (g a) = j a) → g ∈ Gal F := fun g h =>
    mem_Gal.2 fun a ha => j.injective (h ⟨a, ha⟩)
  refine ⟨{ k := ℝ, Ω := ℂ, j := j, cm := cm }, c, hd, fun a => ?_, ⟨j, fun z => (hc' z).symm⟩,
    gal c fun a => ?_, fun z hz => ?_, fun Φ hΦ z hz => ?_⟩
  · rw [hr]; exact InfinitePlace.norm_embedding_of_isReal hw a
  · rw [← hc', cm, Complex.coe_algebraMap, Complex.conj_ofReal]
  · show j z ∈ Set.range (algebraMap ℝ ℂ)
    rw [real, hc', hz]
  · obtain ⟨g, hg⟩ := ext_gal j Φ
    have gF : g ∈ Gal F := gal g fun a => by rw [← hg, hΦ, ← hj]
    have := hz g gF
    change j (g z) ∈ Set.range (algebraMap ℝ ℂ) at this
    rw [hg]; exact (real _).1 this

end MoretBaillyTheory.LocalFieldEmbeddings
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule ComplexConjugate
open scoped Classical Pointwise
noncomputable section
namespace MoretBaillyTheory.LocalFieldEmbeddings

theorem mexists (F : Fld) [FiniteDimensional ℚ F] (P : Ideal Zb) [P.IsMaximal] :
    ∃ m : ℕ, m ≠ 0 ∧ (m : 𝓞 F) ∈ P.under (𝓞 F) := by
  have : NumberField F := nf F
  refine ⟨Ideal.absNorm (P.under (𝓞 F)), fun h => under_ne_bot F P (Ideal.absNorm_eq_zero_iff.1 h),
    Ideal.absNorm_mem _⟩

theorem totReal (F N : Fld) (hF : IsTotallyReal F) (hGO : GalOver F N) (Rt : InfinitePlace F → Qb → Prop)
    (h : ∀ w (Φ : Qb →+* ℂ), (∀ a : F, Φ a = w.embedding a) → ∀ z, (∀ g ∈ Gal F, Rt w (g z)) →
      conj (Φ z) = Φ z) (hN : ∀ w, ∀ z ∈ N, Rt w z) : IsTotallyReal N := by
  refine ⟨fun v => ?_⟩
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  obtain ⟨Φ, hΦ⟩ := ext_emb N v.embedding
  let ψ : F →+* ℂ := Φ.comp (algebraMap F Qb)
  have hψ : ComplexEmbedding.IsReal ψ := InfinitePlace.isReal_mk_iff.1 (hF.isReal (InfinitePlace.mk ψ))
  have e := InfinitePlace.embedding_mk_eq_of_isReal hψ
  ext n
  rw [ComplexEmbedding.conjugate_coe_eq, ← hΦ]
  refine h (InfinitePlace.mk ψ) Φ (fun a => by rw [e]; rfl) n fun g hg => hN _ _ ?_
  refine mem_of_fixed fun k hk => ?_
  have := mem_Gal.1 (hGO.2 g⁻¹ (inv_mem hg) k hk) n n.2
  simp only [inv_inv, AlgEquiv.mul_apply] at this
  have := congrArg g this
  simpa [AlgEquiv.aut_inv] using this

end MoretBaillyTheory.LocalFieldEmbeddings
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule
open scoped Classical Pointwise NNReal Valued
noncomputable section
namespace MoretBaillyTheory.LocalFieldEmbeddings

theorem res_fin {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) :
    Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) :=
  Nat.finite_of_card_ne_zero (by rw [AutomorphyLiftingStatement.card_res w, Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot)

theorem proper {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) :
    ProperSpace (w.adicCompletion E) :=
  Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField.2
    ⟨inferInstance, inferInstanceAs (IsDiscreteValuationRing (w.adicCompletionIntegers E)),
      res_fin w⟩

def pj {Ω : Type} [Field Ω] (V : Valuation Ω ℝ≥0) (j : Qb →+* Ω) : Ideal Zb where
  carrier := {a | V (j a) < 1}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact lt_of_le_of_lt (V.map_add _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := fun c a ha => by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
    exact mul_lt_one_of_nonneg_of_lt_one_right (int_le V j c) zero_le ha

theorem pj_isPrime {Ω : Type} [Field Ω] (V : Valuation Ω ℝ≥0) (j : Qb →+* Ω) : (pj V j).IsPrime := by
  refine ⟨fun h => ?_, fun {a b} h => ?_⟩
  · have : (1 : Zb) ∈ pj V j := h ▸ Submodule.mem_top
    change V (j ((1 : Zb) : Qb)) < 1 at this
    simp at this
  · change V (j ((a * b : Zb) : Qb)) < 1 at h
    change V (j a) < 1 ∨ V (j b) < 1
    rw [show ((a * b : Zb) : Qb) = a * b from rfl, map_mul, map_mul] at h
    by_contra hc
    push Not at hc
    have := mul_le_mul' hc.1 hc.2
    rw [one_mul] at this
    exact absurd h (not_lt.2 this)

theorem finLoc (F : Fld) [FiniteDimensional ℚ F] (P : Ideal Zb) [P.IsMaximal] :
    ∃ x : LF F, DenseRange (algebraMap F x.k) ∧
      (∀ a : 𝓞 F, ‖algebraMap F x.k a‖ < 1 ↔ algebraMap (𝓞 F) Zb a ∈ P) ∧
      (∀ z, x.Rat z ↔ ∀ g ∈ AutomorphyLiftingStatement.loc F P, g z = z) ∧
      ∀ O, IsValuationRingOf O P → ∀ z p, x.j z = algebraMap _ _ (p : x.k) → (O.valuation z < 1 ↔ ‖p‖ < 1) := by
  have : NumberField F := nf F
  let v := placeUnderMaximalIdeal₃ F P
  let k := v.adicCompletion F
  have : ProperSpace k := proper v
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  let Ω := AlgebraicClosure k
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have : IsGalois k Ω := IsAlgClosure.isGalois k Ω
  obtain ⟨V, hV, hτ⟩ := spec k
  obtain ⟨j₀, hj₀⟩ := ext_emb F ((algebraMap k Ω).comp (algebraMap F k))
  have hn : ∀ a : 𝓞 F, ‖algebraMap F k a‖ < 1 ↔ a ∈ v.asIdeal := fun a =>
    FinitePlace.norm_lt_one_iff_mem (K := F) (v := v) a
  have hu : (pj V j₀).under (𝓞 F) = P.under (𝓞 F) := by
    ext a
    change V (j₀ ((algebraMap (𝓞 F) Zb a : Zb) : Qb)) < 1 ↔ a ∈ v.asIdeal
    rw [coe_alg, hj₀, RingHom.comp_apply, hV, ← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]
    exact hn a
  have := pj_isPrime V j₀
  obtain ⟨g, hg, e⟩ := trans_primes F (pj V j₀) P hu
  let j : Qb →+* Ω := j₀.comp (g⁻¹ : G).toRingEquiv.toRingHom
  have hj : ∀ z, j z = j₀ ((g⁻¹ : G) z) := fun _ => rfl
  have cm : ∀ a : F, j a = algebraMap k Ω (algebraMap F k a) := fun a => by
    rw [hj, mem_Gal.1 (inv_mem hg) _ a.2, hj₀]; rfl
  have hP : ∀ a : Zb, a ∈ P ↔ V (j a) < 1 := fun a => by
    rw [e, Ideal.mem_pointwise_smul_iff_inv_smul_mem, hj, ← coe_smul]; rfl
  have hd : DenseRange (algebraMap F k) := HeightOneSpectrum.denseRange_algebraMap F v
  obtain ⟨h1, h2⟩ := gen F V j hd hV hτ cm P hP
  exact ⟨{ k := k, Ω := Ω, j := j, cm := cm }, hd, fun a => (hn a).trans Iff.rfl, h1, h2⟩

end MoretBaillyTheory.LocalFieldEmbeddings
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule ComplexConjugate MoretBaillyTheory.LocalFieldEmbeddings
open scoped Classical Pointwise
noncomputable section
namespace MoretBaillyTheory

theorem localCompletionsExist₂ : MoretBaillyTheory.T.LocalCompletionsExist := by
  intro F hTR S hmax huniq
  obtain ⟨hfd, hF⟩ := hTR
  have : NumberField F := nf F
  have hmx : ∀ P : S, P.1.IsMaximal := fun P => hmax P.1 P.2
  choose xf hxf using fun P : S => @finLoc F _ P.1 (hmx P)
  choose xr c hxr using fun w : InfinitePlace F => realLoc F w (hF.isReal w)
  refine ⟨InfinitePlace F, inferInstance, inferInstance, Sum.elim xf xr, c, ?_, fun P => (hxf P).2.2,
    fun w => ⟨(hxr w).2.2.1, (hxr w).2.2.2.1, (hxr w).2.2.2.2.1⟩, fun N hN hGO hR => ⟨hN, ?_⟩⟩
  · refine wa (fun v => (Sum.elim xf xr v).k) ?_ ?_ ?_
    · rintro (P | w)
      · exact (hxf P).1
      · exact (hxr w).1
    · rintro (P | w)
      · have := hmx P
        obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (under_ne_bot F P.1)
        refine ⟨(b : F)⁻¹, ?_⟩
        have h1 := ((hxf P).2.1 b).2 hb
        have h0 : (b : F) ≠ 0 := fun h => hb0 (RingOfIntegers.coe_eq_zero_iff.1 h)
        have hp : 0 < ‖algebraMap F (xf P).k b‖ := norm_pos_iff.2 ((map_ne_zero _).2 h0)
        show 1 < ‖algebraMap F (xf P).k (b : F)⁻¹‖
        rw [map_inv₀, norm_inv]; exact one_lt_inv₀ hp |>.2 h1
      · refine ⟨2, ?_⟩
        show 1 < ‖algebraMap F (xr w).k 2‖
        rw [(hxr w).2.1, ← InfinitePlace.norm_embedding_eq, map_ofNat]; norm_num
    · have fin : ∀ P : S, ∃ a : F, ‖algebraMap F (xf P).k a‖ < 1 ∧ ∀ w : InfinitePlace F, 1 ≤ w a := fun P => by
        have := hmx P
        obtain ⟨m, hm0, hm⟩ := mexists F P.1
        refine ⟨(m : F), ?_, fun w => ?_⟩
        · have := ((hxf P).2.1 (m : 𝓞 F)).2 hm
          simpa using this
        · rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
          exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
      rintro (P | w) (P' | w') hne
      · have hPP : P.1 ≠ P'.1 := fun h => hne (congrArg Sum.inl (Subtype.ext h))
        have := hmx P
        have := hmx P'
        have : ¬ P.1.under (𝓞 F) ≤ P'.1.under (𝓞 F) := fun hle => by
          have e := (Ideal.IsMaximal.eq_of_le inferInstance (Ideal.IsMaximal.ne_top inferInstance) hle)
          obtain ⟨g, hg, e'⟩ := trans_primes F P.1 P'.1 e
          exact hPP (huniq P.1 P.2 P'.1 P'.2 ⟨g, hg, e'⟩)
        obtain ⟨b, hb, hb'⟩ := Set.not_subset.1 this
        refine ⟨b, fun h => hb' ?_⟩
        exact ((hxf P').2.1 b).1 (h.1 (((hxf P).2.1 b).2 hb))
      · obtain ⟨a, h1, h2⟩ := fin P
        refine ⟨a, fun h => ?_⟩
        have := h.1 h1
        change ‖algebraMap F (xr w').k a‖ < 1 at this
        rw [(hxr w').2.1] at this
        exact absurd (h2 w') (not_le.2 this)
      · obtain ⟨a, h1, h2⟩ := fin P'
        refine ⟨a, fun h => ?_⟩
        have := h.2 h1
        change ‖algebraMap F (xr w).k a‖ < 1 at this
        rw [(hxr w).2.1] at this
        exact absurd (h2 w) (not_le.2 this)
      · have hw : w ≠ w' := fun h => hne (congrArg Sum.inr h)
        rw [Ne, InfinitePlace.eq_iff_isEquiv, AbsoluteValue.isEquiv_iff_lt_one_iff] at hw
        obtain ⟨a, ha⟩ := not_forall.1 hw
        refine ⟨a, ?_⟩
        change ¬ (‖algebraMap F (xr w).k a‖ < 1 ↔ ‖algebraMap F (xr w').k a‖ < 1)
        rw [(hxr w).2.1, (hxr w').2.1]; exact ha
  · exact totReal F N hF hGO (fun w z => (xr w).Rat z) (fun w => (hxr w).2.2.2.2.2) hR

end MoretBaillyTheory
end
end
